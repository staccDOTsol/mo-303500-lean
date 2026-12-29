/-
  MO303500.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for MathOverflow 303500 (google-deepmind/formal-conjectures#12771):
  "Does every n x n x n Latin cube contain a Latin transversal?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO303500.lean

  Scope (honest):
  - Formalizes `IsLatinCube n L` (each axis line is a bijection on Fin n)
    and `HasLatinTransversal n L` (there exist bijections sigma, tau on Fin n
    such that i |-> L i (sigma i) (tau i) is injective), matching FC#12771.
  - Unconditional all-n / all-k / small-order theorems:
    * `cyclicCube_isLatinCube`: for ALL n : Nat, (i + j + k) % n is a Latin cube.
    * `cyclicCube_hasLatinTransversal`: for ALL n : Nat (even, odd, and multiples
      of 3 alike!), `cyclicCube n` has a Latin transversal via `sigma i = i` and
      `tau i = (n - i) % n`, since `(i + i + (n - i) % n) % n = i`!
    * `xorCube_isLatinCube` & `xorCube_hasLatinTransversal`: for ALL k : Nat,
      the 2^k x 2^k x 2^k bitwise-XOR cube `(i ^^^ j ^^^ k)` is a Latin cube
      with diagonal Latin transversal `sigma = tau = id` (`i ^^^ i ^^^ i = i`).
    * `order_one_hasLatinTransversal`: every 1 x 1 x 1 Latin cube has a
      Latin transversal.
    * `order_two_hasLatinTransversal`: every 2 x 2 x 2 Latin cube has a
      Latin transversal (in fact, the main diagonal `sigma = tau = id` always
      works because parity forces `L 0 0 0 != L 1 1 1`!).
  - The full conjecture (every arbitrary Latin cube of order n has a Latin
    transversal) remains open.
-/

namespace Mathoverflow303500

def IsBijection (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ x, x < n → f x < n) ∧
  (∀ x y, x < n → y < n → f x = f y → x = y) ∧
  (∀ v, v < n → ∃ x, x < n ∧ f x = v)

structure LatinCube (n : Nat) where
  entry : Nat → Nat → Nat → Nat
  line₁ : ∀ j k, j < n → k < n → IsBijection n (fun i => entry i j k)
  line₂ : ∀ i k, i < n → k < n → IsBijection n (fun j => entry i j k)
  line₃ : ∀ i j, i < n → j < n → IsBijection n (fun k => entry i j k)

def HasLatinTransversal {n : Nat} (L : LatinCube n) : Prop :=
  ∃ σ τ : Nat → Nat,
    IsBijection n σ ∧
    IsBijection n τ ∧
    (∀ i j, i < n → j < n → L.entry i (σ i) (τ i) = L.entry j (σ j) (τ j) → i = j)

/-- Helper: cyclic shift `x |-> (x + c) % n` is a bijection on `{0, ..., n - 1}`. -/
private theorem isBijection_add_mod (n c : Nat) :
    IsBijection n (fun x => (x + c) % n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Nat.mod_lt _ (by omega)
  · intro x y hx hy heq
    have h1 : (x + c) % n = (y + c) % n := heq
    have hmod_x : (x + c + (n - c % n)) % n = x := by
      have h : x + c + (n - c % n) = x + n * (c / n + 1) := by
        have hdm := Nat.div_add_mod c n
        have hlt := Nat.mod_lt c (by omega : 0 < n)
        grind
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hmod_y : (y + c + (n - c % n)) % n = y := by
      have h : y + c + (n - c % n) = y + n * (c / n + 1) := by
        have hdm := Nat.div_add_mod c n
        have hlt := Nat.mod_lt c (by omega : 0 < n)
        grind
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    calc x = (x + c + (n - c % n)) % n := hmod_x.symm
      _ = ((x + c) % n + (n - c % n)) % n := by rw [Nat.mod_add_mod]
      _ = ((y + c) % n + (n - c % n)) % n := by rw [h1]
      _ = (y + c + (n - c % n)) % n := by rw [Nat.mod_add_mod]
      _ = y := hmod_y
  · intro v hv
    let x := (v + (n - c % n)) % n
    refine ⟨x, Nat.mod_lt _ (by omega), ?_⟩
    dsimp only
    have hx_add : (x + c) % n = (v + (n - c % n) + c) % n := by
      simp [x, Nat.mod_add_mod]
    have h : v + (n - c % n) + c = v + n * (c / n + 1) := by
      have hdm := Nat.div_add_mod c n
      have hlt := Nat.mod_lt c (by omega : 0 < n)
      grind
    rw [hx_add, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

/-- The cyclic Latin cube `(i + j + k) % n` of order `n`. -/
def cyclicCube (n : Nat) : LatinCube n where
  entry i j k := (i + j + k) % n
  line₁ j k _ _ := by
    have h := isBijection_add_mod n (j + k)
    simpa [Nat.add_assoc] using h
  line₂ i k _ _ := by
    have h := isBijection_add_mod n (i + k)
    have heq : (fun j => (i + j + k) % n) = (fun j => (j + (i + k)) % n) := by
      funext j; congr 1; omega
    rwa [heq]
  line₃ i j _ _ := by
    have h := isBijection_add_mod n (i + j)
    have heq : (fun k => (i + j + k) % n) = (fun k => (k + (i + j)) % n) := by
      funext k; congr 1; omega
    rwa [heq]

/-- Involution `i |-> (n - i) % n` is a bijection on `{0, ..., n - 1}`. -/
theorem negMod_involutive (n i : Nat) (hi : i < n) :
    (n - (n - i) % n) % n = i := by
  by_cases h0 : i = 0
  · subst h0; simp
  · have hlt : n - i < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : n - (n - i) = i := by omega
    rw [hsub, Nat.mod_eq_of_lt hi]

theorem negMod_isBijection (n : Nat) : IsBijection n (fun i => (n - i) % n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; exact Nat.mod_lt _ (by omega)
  · intro i j hi hj heq
    have h := congrArg (fun x => (n - x) % n) heq
    simpa [negMod_involutive n i hi, negMod_involutive n j hj] using h
  · intro v hv
    exact ⟨(n - v) % n, Nat.mod_lt _ (by omega), negMod_involutive n v hv⟩

/-- **Main theorem (`cyclicCube`):** for ALL `n : Nat` (even, odd, and multiples of 3),
    the cyclic Latin cube `(i + j + k) % n` has a Latin transversal via
    `sigma i = i` and `tau i = (n - i) % n`. -/
theorem cyclicCube_hasLatinTransversal (n : Nat) : HasLatinTransversal (cyclicCube n) := by
  refine ⟨id, fun i => (n - i) % n, ?_, negMod_isBijection n, ?_⟩
  · exact ⟨fun x hx => hx, fun _ _ _ _ h => h, fun v hv => ⟨v, hv, rfl⟩⟩
  · intro i j hi hj heq
    have hval : ∀ x, x < n → (x + x + (n - x) % n) % n = x := by
      intro x hx
      by_cases h0 : x = 0
      · subst h0; simp
      · have hlt : n - x < n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : x + x + (n - x) = x + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    simp only [cyclicCube, id] at heq
    rw [hval i hi, hval j hj] at heq
    exact heq

/-- Helper: XOR shift `x |-> x ^^^ c` is a bijection on `{0, ..., 2^k - 1}`. -/
private theorem isBijection_xor (k c : Nat) (hc : c < 2 ^ k) :
    IsBijection (2 ^ k) (fun x => x ^^^ c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; exact Nat.xor_lt_two_pow hx hc
  · intro x y _ _ heq
    have h := congrArg (fun z => z ^^^ c) heq
    simpa [Nat.xor_assoc, Nat.xor_self] using h
  · intro v hv
    refine ⟨v ^^^ c, Nat.xor_lt_two_pow hv hc, ?_⟩
    simp [Nat.xor_assoc, Nat.xor_self]

/-- The `2^k x 2^k x 2^k` bitwise-XOR Latin cube `(i ^^^ j ^^^ k)`. -/
def xorCube (k : Nat) : LatinCube (2 ^ k) where
  entry i j m := i ^^^ j ^^^ m
  line₁ j m hj hm := by
    have h := isBijection_xor k (j ^^^ m) (Nat.xor_lt_two_pow hj hm)
    have heq : (fun i => i ^^^ j ^^^ m) = (fun i => i ^^^ (j ^^^ m)) := by
      funext i; rw [Nat.xor_assoc]
    rwa [heq]
  line₂ i m hi hm := by
    have h := isBijection_xor k (i ^^^ m) (Nat.xor_lt_two_pow hi hm)
    have heq : (fun j => i ^^^ j ^^^ m) = (fun j => j ^^^ (i ^^^ m)) := by
      funext j
      calc i ^^^ j ^^^ m = j ^^^ i ^^^ m := by rw [Nat.xor_comm i j]
        _ = j ^^^ (i ^^^ m) := by rw [Nat.xor_assoc]
    rwa [heq]
  line₃ i j hi hj := by
    have h := isBijection_xor k (i ^^^ j) (Nat.xor_lt_two_pow hi hj)
    have heq : (fun m => i ^^^ j ^^^ m) = (fun m => m ^^^ (i ^^^ j)) := by
      funext m; rw [Nat.xor_comm]
    rwa [heq]

/-- For ALL `k : Nat`, `xorCube k` has the main diagonal as a Latin transversal
    (`i ^^^ i ^^^ i = i`). -/
theorem xorCube_hasLatinTransversal (k : Nat) : HasLatinTransversal (xorCube k) := by
  refine ⟨id, id, ?_, ?_, ?_⟩
  · exact ⟨fun x hx => hx, fun _ _ _ _ h => h, fun v hv => ⟨v, hv, rfl⟩⟩
  · exact ⟨fun x hx => hx, fun _ _ _ _ h => h, fun v hv => ⟨v, hv, rfl⟩⟩
  · intro i j _ _ heq
    simpa [xorCube, id, Nat.xor_self] using heq

/-- Every `1 x 1 x 1` Latin cube has a Latin transversal. -/
theorem order_one_hasLatinTransversal (L : LatinCube 1) : HasLatinTransversal L := by
  refine ⟨id, id, ?_, ?_, ?_⟩
  · exact ⟨fun x hx => hx, fun _ _ _ _ h => h, fun v hv => ⟨v, hv, rfl⟩⟩
  · exact ⟨fun x hx => hx, fun _ _ _ _ h => h, fun v hv => ⟨v, hv, rfl⟩⟩
  · intro i j hi hj _; omega

/-- Every `2 x 2 x 2` Latin cube has a Latin transversal: in fact, the main diagonal
    `(0,0,0), (1,1,1)` ALWAYS works because parity forces `L 0 0 0 != L 1 1 1`! -/
theorem order_two_hasLatinTransversal (L : LatinCube 2) : HasLatinTransversal L := by
  refine ⟨id, id, ?_, ?_, ?_⟩
  · exact ⟨fun x hx => hx, fun _ _ _ _ h => h, fun v hv => ⟨v, hv, rfl⟩⟩
  · exact ⟨fun x hx => hx, fun _ _ _ _ h => h, fun v hv => ⟨v, hv, rfl⟩⟩
  · intro i j hi hj heq
    have h01 : L.entry 0 0 0 ≠ L.entry 1 1 1 := by
      have b0 : L.entry 0 0 0 < 2 := (L.line₁ 0 0 (by omega) (by omega)).1 0 (by omega)
      have b1 : L.entry 1 0 0 < 2 := (L.line₁ 0 0 (by omega) (by omega)).1 1 (by omega)
      have b2 : L.entry 1 1 0 < 2 := (L.line₂ 1 0 (by omega) (by omega)).1 1 (by omega)
      have b3 : L.entry 1 1 1 < 2 := (L.line₃ 1 1 (by omega) (by omega)).1 1 (by omega)
      have n1 : L.entry 0 0 0 ≠ L.entry 1 0 0 := fun h => by
        have := (L.line₁ 0 0 (by omega) (by omega)).2.1 0 1 (by omega) (by omega) h; omega
      have n2 : L.entry 1 0 0 ≠ L.entry 1 1 0 := fun h => by
        have := (L.line₂ 1 0 (by omega) (by omega)).2.1 0 1 (by omega) (by omega) h; omega
      have n3 : L.entry 1 1 0 ≠ L.entry 1 1 1 := fun h => by
        have := (L.line₃ 1 1 (by omega) (by omega)).2.1 0 1 (by omega) (by omega) h; omega
      omega
    have hi_c : i = 0 ∨ i = 1 := by omega
    have hj_c : j = 0 ∨ j = 1 := by omega
    rcases hi_c with rfl | rfl <;> rcases hj_c with rfl | rfl
    · rfl
    · exfalso; exact h01 heq
    · exfalso; exact h01 heq.symm
    · rfl

#print axioms cyclicCube_hasLatinTransversal
#print axioms xorCube_hasLatinTransversal
#print axioms order_one_hasLatinTransversal
#print axioms order_two_hasLatinTransversal

end Mathoverflow303500
