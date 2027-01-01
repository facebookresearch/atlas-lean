/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Long words of operators on a module graded modulo four without zero component

Let operators of degree `1` and `-1`, called letters, act on a module with subgroups `lev k`, `k`
modulo four, where `lev 0 = 0`. Let `S₀ ⊆ S₁ ⊆ S₂ ⊆ S₃` be sets of letters such that every
commutator of a letter of degree `1` with one of degree `-1` from `S₀` is a signed sum of
commutators of such letters from `S₁` generic for `S₀`, also one of such letters from `S₂` generic
for `S₁`, and one of such letters from `S₃` generic for `S₂` (`Tower`). Then all words of
twenty-four letters from `S₀` vanish on `lev 2` (`long_words`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.GradedWords

variable {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]

/-- The degree of a word: the sum of the degrees of its letters. -/
def deg (l : List (A × ℤ)) : ℤ := (l.map Prod.snd).sum

/-- The product of the letters of a word; the last letter acts first. -/
def wd (l : List (A × ℤ)) : A := (l.map Prod.fst).prod

omit [Ring A] in
@[simp] private theorem deg_nil : deg ([] : List (A × ℤ)) = 0 := rfl

omit [Ring A] in
@[simp] private theorem deg_cons (z : A × ℤ) (l) : deg (z :: l) = z.2 + deg l := by simp [deg]

omit [Ring A] in
@[simp] private theorem deg_append (l l' : List (A × ℤ)) : deg (l ++ l') = deg l + deg l' :=
    by simp [deg]

@[simp] private theorem wd_nil : wd ([] : List (A × ℤ)) = 1 := rfl

/-- The product of a word with one more letter in front. -/
@[simp] theorem wd_cons (z : A × ℤ) (l) : wd (z :: l) = z.1 * wd l := by simp [wd]

@[simp] private theorem wd_append (l l' : List (A × ℤ)) : wd (l ++ l') = wd l * wd l' := by simp
    [wd]

/-- The iterated commutator of `y` with the letters of a word; the last letter comes first. -/
def comm (y : A) : List (A × ℤ) → A
  | [] => y
  | z :: l => comm y l * z.1 - z.1 * comm y l

/-- The components `lev k` of the module are periodic modulo four, with `lev 0 = 0`. -/
structure Levels (lev : ℤ → AddSubgroup E) : Prop where
  /-- The components are periodic modulo four. -/
  per : ∀ k, lev (k + 4) = lev k
  /-- The components of degree divisible by four are zero. -/
  zero : ∀ k, 4 ∣ k → lev k = ⊥

/-- The letters in `S` have degree `1` or `-1`, and a letter of degree `d` maps each component
`lev k` into `lev (k + d)`. -/
structure Letters (lev : ℤ → AddSubgroup E) (S : Set (A × ℤ)) : Prop where
  /-- The letters in `S` have degree `1` or `-1`. -/
  sign : ∀ z ∈ S, z.2 = 1 ∨ z.2 = -1
  /-- A letter of degree `d` in `S` maps each component `lev k` into `lev (k + d)`. -/
  map : ∀ z ∈ S, ∀ k, ∀ e ∈ lev k, z.1 • e ∈ lev (k + z.2)

/-- The operator `y`, taken with degree `d`, is generic for the letters in `S`: its iterated
commutators with letters from `S` vanish whenever the sum of `d` and the degrees of these letters is
divisible by four. -/
def Generic (S : Set (A × ℤ)) (y : A) (d : ℤ) : Prop :=
  ∀ l : List (A × ℤ), (∀ z ∈ l, z ∈ S) → 4 ∣ d + deg l → comm y l = 0

variable {lev : ℤ → AddSubgroup E} {S : Set (A × ℤ)}

private theorem wd_smul_mem (hS : Letters lev S) (l : List (A × ℤ)) (hl : ∀ z ∈ l, z ∈ S) {k : ℤ}
    {e : E}
    (he : e ∈ lev k) : wd l • e ∈ lev (k + deg l) := by
  induction l with
  | nil => simpa using he
  | cons z l ih =>
    have h1 := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have h2 := hS.map z (hl z List.mem_cons_self) _ _ h1
    rw [wd_cons, mul_smul, deg_cons, show k + (z.2 + deg l) = k + deg l + z.2 by ring]
    exact h2

/-- **Paths.** Under `Levels lev` and `Letters lev S`, a word from `S` acts as zero on `lev k` if
`1 ≤ k ≤ 3` and `k` plus the degree of the word lies outside `[1,3]`. -/
private theorem wd_smul_eq_zero (hlev : Levels lev) (hS : Letters lev S) (l : List (A × ℤ))
    (hl : ∀ z ∈ l, z ∈ S) {k : ℤ} (hk : 1 ≤ k ∧ k ≤ 3) {e : E} (he : e ∈ lev k)
    (hout : k + deg l ≤ 0 ∨ 4 ≤ k + deg l) : wd l • e = 0 := by
  induction l with
  | nil => simp only [deg_nil] at hout; omega
  | cons z l ih =>
    have hl' : ∀ z ∈ l, z ∈ S := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    by_cases h : k + deg l ≤ 0 ∨ 4 ≤ k + deg l
    · rw [wd_cons, mul_smul, ih hl' h, smul_zero]
    · have h1 := wd_smul_mem hS (z :: l) hl he
      have h2 := hS.sign z (hl z List.mem_cons_self)
      rw [deg_cons] at hout
      rw [hlev.zero _ (by rw [deg_cons]; omega)] at h1
      simpa using h1

private theorem comm_smul_mem (hS : Letters lev S) {y : A} {d : ℤ}
    (hy : ∀ k, ∀ e ∈ lev k, y • e ∈ lev (k + d)) (l : List (A × ℤ)) (hl : ∀ z ∈ l, z ∈ S) :
    ∀ k, ∀ e ∈ lev k, comm y l • e ∈ lev (k + (d + deg l)) := by
  induction l with
  | nil => simpa [comm] using hy
  | cons z l ih =>
    intro k e he
    have hz := hS.map z (hl z List.mem_cons_self)
    have hl' := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have h1 := hl' _ _ (hz k e he)
    have h2 := hz _ _ (hl' k e he)
    rw [comm, sub_smul, mul_smul, mul_smul, deg_cons]
    refine sub_mem ?_ ?_
    · rwa [show k + z.2 + (d + deg l) = k + (d + (z.2 + deg l)) by ring] at h1
    · rwa [show k + (d + deg l) + z.2 = k + (d + (z.2 + deg l)) by ring] at h2

/-- Assume `Letters lev S`, and let `y` be generic for `S`, with degree `d = ±1`. An iterated
commutator of `y` with letters from `S` vanishes if `d` times its total degree lies outside
`[1, 3]`. -/
private theorem comm_eq_zero_of_range (hS : Letters lev S) {y : A} {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hy : Generic S y d) (l : List (A × ℤ)) (hl : ∀ z ∈ l, z ∈ S)
    (hr : ¬ (1 ≤ d * (d + deg l) ∧ d * (d + deg l) ≤ 3)) : comm y l = 0 := by
  induction l with
  | nil =>
    simp only [deg_nil] at hr
    rcases hd with rfl | rfl <;> omega
  | cons z l ih =>
    have hl' : ∀ z ∈ l, z ∈ S := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    by_cases h : 1 ≤ d * (d + deg l) ∧ d * (d + deg l) ≤ 3
    · refine hy _ hl ?_
      have h2 := hS.sign z (hl z List.mem_cons_self)
      rw [deg_cons] at hr ⊢
      rcases hd with rfl | rfl <;> omega
    · rw [comm, ih hl' h, zero_mul, mul_zero, sub_zero]

/-- **Two independent letters.** Assume `Levels lev` and `Letters lev S`. Let `y` be generic for
`S`, with degree `d = ±1`, and map each `lev k` into `lev (k + d)`. Let `x` be a letter of degree
`-d` from `S`, and `w` a word of degree zero in letters from `S`. Then `y w x` vanishes on
`lev (2 + d)`. -/
private theorem generic_wd_letter (hlev : Levels lev) (hS : Letters lev S) {y : A} {d : ℤ}
    (hd : d = 1 ∨ d = -1) (hy : Generic S y d) (hym : ∀ k, ∀ e ∈ lev k, y • e ∈ lev (k + d))
    {x : A × ℤ} (hx : x ∈ S) (hxd : x.2 = -d) {e : E} (he : e ∈ lev (2 + d)) (w : List (A × ℤ))
    (hw : ∀ z ∈ w, z ∈ S) (hw0 : deg w = 0) : (y * wd w * x.1) • e = 0 := by
  have hxe : x.1 • e ∈ lev 2 := by
    have h := hS.map x hx _ _ he
    rwa [hxd, show 2 + d + -d = 2 by ring] at h
  have key : ∀ p : List (A × ℤ), (∀ z ∈ p, z ∈ S) → ∀ q l : List (A × ℤ), (∀ z ∈ q, z ∈ S) →
      (∀ z ∈ l, z ∈ S) → deg l + deg p + deg q = 0 →
      (wd q * comm y l * wd p * x.1) • e = 0 := by
    intro p
    induction p with
    | nil =>
      intro _ q l hq hl h0
      rw [deg_nil, add_zero] at h0
      rw [wd_nil, mul_one, mul_smul, mul_smul]
      by_cases hr : 1 ≤ d * (d + deg l) ∧ d * (d + deg l) ≤ 3
      · by_cases h1 : deg l = 0
        · -- the commutator has degree `d`
          have h2 : comm y (x :: l) = 0 := hy _ (by
            rintro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hx
            · exact hl z hz) ⟨0, by rw [deg_cons, hxd, h1]; ring⟩
          have h3 : comm y l • e = 0 := by
            have h := comm_smul_mem hS hym l hl _ _ he
            rw [hlev.zero _ (by rcases hd with rfl | rfl <;> omega)] at h
            simpa using h
          rw [comm, sub_eq_zero] at h2
          rw [← mul_smul (comm y l), h2, mul_smul, h3, smul_zero, smul_zero]
        · by_cases h2 : d * (d + deg l) = 2
          · have h := comm_smul_mem hS hym l hl _ _ hxe
            rw [hlev.zero _ (by rcases hd with rfl | rfl <;> omega)] at h
            rw [show comm y l • x.1 • e = 0 by simpa using h, smul_zero]
          · -- the commutator has degree `3 d`, and the rest of the word leads out
            have h := comm_smul_mem hS hym l hl _ _ hxe
            rcases hd with rfl | rfl
            · have h3 : (2 : ℤ) + (1 + deg l) = 1 + 4 := by omega
              rw [h3, hlev.per] at h
              exact wd_smul_eq_zero hlev hS q hq (by omega) h (by omega)
            · have h3 : (2 : ℤ) + (-1 + deg l) + 4 = 3 := by omega
              rw [← hlev.per, h3] at h
              exact wd_smul_eq_zero hlev hS q hq (by omega) h (by omega)
      · rw [comm_eq_zero_of_range hS hd hy l hl hr, zero_smul, smul_zero]
    | cons z p ih =>
      intro hp q l hq hl h0
      have hz : z ∈ S := hp z List.mem_cons_self
      have hp' : ∀ z ∈ p, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem _ hz)
      have h1 := ih hp' (q ++ [z]) l (by
        intro z' hz'
        rcases List.mem_append.mp hz' with h | h
        · exact hq z' h
        · rw [List.mem_singleton.mp h]; exact hz) hl (by
        rw [deg_cons] at h0
        rw [deg_append, deg_cons, deg_nil]; omega)
      have h2 := ih hp' q (z :: l) hq (by
        intro z' hz'
        rcases List.mem_cons.mp hz' with rfl | h
        · exact hz
        · exact hl z' h) (by
        rw [deg_cons] at h0 ⊢; omega)
      have h3 : wd q * comm y l * wd (z :: p) * x.1 =
          wd (q ++ [z]) * comm y l * wd p * x.1 + wd q * comm y (z :: l) * wd p * x.1 := by
        rw [wd_cons, wd_append, wd_cons, wd_nil, comm]
        noncomm_ring
      rw [h3, add_smul, h1, h2, add_zero]
  have h := key w hw [] [] (by simp) (by simp) (by simpa using hw0)
  simpa [comm] using h

/-- The subgroup generated by the commutators `x * y - y * x` of letters `x`, `y` of degrees `1`,
`-1` from `T` that are generic for the letters in `S`. -/
def Expansions (S T : Set (A × ℤ)) : AddSubgroup A :=
  AddSubgroup.closure {t | ∃ x y : A, (x, 1) ∈ T ∧ (y, -1) ∈ T ∧ Generic S x 1 ∧ Generic S y (-1) ∧
    t = x * y - y * x}

/-- Sets of letters `S₀ ⊆ S₁ ⊆ S₂ ⊆ S₃`, with `Letters lev S₃`, such that, for `i ≤ 2`, the
commutators of letters of degrees `1` and `-1` from `S₀` are signed sums of commutators of such
letters from the set `i + 1` that are generic for the set `i`. -/
structure Tower (lev : ℤ → AddSubgroup E) (S₀ S₁ S₂ S₃ : Set (A × ℤ)) : Prop where
  /-- The letters in `S₀` belong to `S₁`. -/
  h₀₁ : S₀ ⊆ S₁
  /-- The letters in `S₁` belong to `S₂`. -/
  h₁₂ : S₁ ⊆ S₂
  /-- The letters in `S₂` belong to `S₃`. -/
  h₂₃ : S₂ ⊆ S₃
  /-- The letters in `S₃` have degree `1` or `-1` and shift the components by their degrees. -/
  letters : Letters lev S₃
  /-- Commutators of letters from `S₀` of degrees `1` and `-1`, in that order, lie in the subgroup
  generated by the commutators of such letters from `S₁` that are generic for `S₀`. -/
  exp₁ : ∀ a b : A, (a, 1) ∈ S₀ → (b, -1) ∈ S₀ → a * b - b * a ∈ Expansions S₀ S₁
  /-- Commutators of letters from `S₀` of degrees `1` and `-1`, in that order, lie in the subgroup
  generated by the commutators of such letters from `S₂` that are generic for `S₁`. -/
  exp₂ : ∀ a b : A, (a, 1) ∈ S₀ → (b, -1) ∈ S₀ → a * b - b * a ∈ Expansions S₁ S₂
  /-- Commutators of letters from `S₀` of degrees `1` and `-1`, in that order, lie in the subgroup
  generated by the commutators of such letters from `S₃` that are generic for `S₂`. -/
  exp₃ : ∀ a b : A, (a, 1) ∈ S₀ → (b, -1) ∈ S₀ → a * b - b * a ∈ Expansions S₂ S₃

variable {S₀ S₁ S₂ S₃ : Set (A × ℤ)}

private theorem Letters.mono {S' : Set (A × ℤ)} (h : S ⊆ S') (hS : Letters lev S') :
    Letters lev S :=
  ⟨fun z hz => hS.sign z (h hz), fun z hz => hS.map z (h hz)⟩

/-- Under `Levels lev` and `Tower lev S₀ S₁ S₂ S₃`, the product `t₃ * t₂ * t₁` of expansions from
stages three, two and one respectively vanishes on `lev 3`. -/
private theorem three_expansions_odd (hlev : Levels lev) (h : Tower lev S₀ S₁ S₂ S₃) {t₁ t₂ t₃ : A}
    (h₁ : t₁ ∈ Expansions S₀ S₁) (h₂ : t₂ ∈ Expansions S₁ S₂) (h₃ : t₃ ∈ Expansions S₂ S₃)
    {e : E} (he : e ∈ lev 3) : (t₃ * t₂ * t₁) • e = 0 := by
  have hL := h.letters
  have hup : ∀ {x : A}, (x, 1) ∈ S₃ → ∀ e ∈ lev 3, x • e = 0 := fun hx e he => by
    have h1 := hL.map _ hx 3 e he
    rw [hlev.zero _ (by norm_num)] at h1
    simpa using h1
  have h13 := h.h₁₂.trans h.h₂₃
  induction h₃ using AddSubgroup.closure_induction with
  | zero => rw [zero_mul, zero_mul, zero_smul]
  | add a b _ _ ha hb => rw [add_mul, add_mul, add_smul, ha, hb, add_zero]
  | neg a _ ha => rw [neg_mul, neg_mul, neg_smul, ha, neg_zero]
  | mem t₃ ht₃ =>
    obtain ⟨x₃, y₃, hx₃, hy₃, -, gy₃, rfl⟩ := ht₃
    induction h₂ using AddSubgroup.closure_induction with
    | zero => rw [mul_zero, zero_mul, zero_smul]
    | add a b _ _ ha hb => rw [mul_add, add_mul, add_smul, ha, hb, add_zero]
    | neg a _ ha => rw [mul_neg, neg_mul, neg_smul, ha, neg_zero]
    | mem t₂ ht₂ =>
      obtain ⟨x₂, y₂, hx₂, hy₂, -, gy₂, rfl⟩ := ht₂
      induction h₁ using AddSubgroup.closure_induction with
      | zero => rw [mul_zero, zero_smul]
      | add a b _ _ ha hb => rw [mul_add, add_smul, ha, hb, add_zero]
      | neg a _ ha => rw [mul_neg, neg_smul, ha, neg_zero]
      | mem t₁ ht₁ =>
        obtain ⟨x₁, y₁, hx₁, hy₁, -, -, rfl⟩ := ht₁
        have hc : ∀ {S : Set (A × ℤ)} {x y : A}, Generic S y (-1) → (x, 1) ∈ S → y * x = x * y :=
          fun gy hx => sub_eq_zero.mp (gy [(_, 1)] (by simpa using hx) (by simp))
        have c21 := hc gy₂ hx₁
        have c31 := hc gy₃ (h.h₁₂ hx₁)
        have c32 := hc gy₃ hx₂
        have m2 : ∀ {x y : A}, (x, 1) ∈ S₃ → (y, -1) ∈ S₃ → ∀ e ∈ lev 3, (x * y) • e ∈ lev 3 :=
          fun hx hy e he => by
            have h1 := hL.map _ hx _ _ (hL.map _ hy 3 e he)
            rw [mul_smul]
            simpa using h1
        have r : ∀ {x y : A}, (x, 1) ∈ S₃ → ∀ e ∈ lev 3, (x * y - y * x) • e = (x * y) • e :=
          fun {x y} hx e he => by rw [sub_smul, mul_smul y x e, hup hx e he, smul_zero, sub_zero]
        have hy : (y₃ * y₂ * y₁) • e = 0 := by
          have h1 := wd_smul_eq_zero hlev hL [(y₃, -1), (y₂, -1), (y₁, -1)] (by
            intro z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact hy₃
            · exact h.h₂₃ hy₂
            · exact h13 hy₁) (k := 3) (by norm_num) he (by simp)
          simpa [mul_assoc] using h1
        have e1 := m2 (h13 hx₁) (h13 hy₁) e he
        rw [mul_smul, mul_smul, r (h13 hx₁) e he, r (h.h₂₃ hx₂) _ e1,
          r hx₃ _ (m2 (h.h₂₃ hx₂) (h.h₂₃ hy₂) _ e1), ← mul_smul, ← mul_smul]
        have h2 : x₃ * y₃ * (x₂ * y₂) * (x₁ * y₁) = x₃ * x₂ * x₁ * (y₃ * y₂ * y₁) := by
          calc x₃ * y₃ * (x₂ * y₂) * (x₁ * y₁) = x₃ * (y₃ * x₂) * (y₂ * x₁) * y₁ := by noncomm_ring
            _ = x₃ * x₂ * (y₃ * x₁) * y₂ * y₁ := by rw [c32, c21]; noncomm_ring
            _ = x₃ * x₂ * x₁ * (y₃ * y₂ * y₁) := by rw [c31]; noncomm_ring
        rw [h2, mul_smul, hy, smul_zero]

/-- Under `Levels lev` and `Tower lev S₀ S₁ S₂ S₃`, three successive up-down pairs from `S₀`
followed by an upward letter from `S₀` and any final operator vanish on `lev 2`. -/
private theorem four_up (hlev : Levels lev) (h : Tower lev S₀ S₁ S₂ S₃)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : A}
    (ha₁ : (a₁, 1) ∈ S₀) (ha₂ : (a₂, 1) ∈ S₀) (ha₃ : (a₃, 1) ∈ S₀) (ha₄ : (a₄, 1) ∈ S₀)
    (hb₁ : (b₁, -1) ∈ S₀) (hb₂ : (b₂, -1) ∈ S₀) (hb₃ : (b₃, -1) ∈ S₀) {e : E} (he : e ∈ lev 2) :
    (b₄ * a₄ * (b₃ * a₃) * (b₂ * a₂) * (b₁ * a₁)) • e = 0 := by
  have h03 := (h.h₀₁.trans h.h₁₂).trans h.h₂₃
  have hL := h.letters
  have hf : a₁ • e ∈ lev 3 := by simpa using hL.map _ (h03 ha₁) 2 e he
  have step : ∀ {a b : A}, (a, 1) ∈ S₀ → (b, -1) ∈ S₀ → ∀ f ∈ lev 3,
      (a * b) • f = (a * b - b * a) • f ∧ (a * b - b * a) • f ∈ lev 3 := fun {a b} ha hb f hf => by
    have h1 := hL.map _ (h03 ha) 3 f hf
    rw [hlev.zero _ (by norm_num)] at h1
    have h2 := hL.map _ (h03 ha) _ _ (hL.map _ (h03 hb) 3 f hf)
    have h3 : (b * a) • f = 0 := by rw [mul_smul, show a • f = 0 by simpa using h1, smul_zero]
    constructor
    · rw [sub_smul, h3, sub_zero]
    · rw [sub_smul, h3, sub_zero, mul_smul]
      simpa using h2
  have s1 := step ha₂ hb₁ _ hf
  have s2 := step ha₃ hb₂ _ s1.2
  have s3 := step ha₄ hb₃ _ s2.2
  have h4 := three_expansions_odd hlev h (h.exp₁ a₂ b₁ ha₂ hb₁) (h.exp₂ a₃ b₂ ha₃ hb₂)
    (h.exp₃ a₄ b₃ ha₄ hb₃) hf
  have h5 : (b₄ * a₄ * (b₃ * a₃) * (b₂ * a₂) * (b₁ * a₁)) • e =
      b₄ • (a₄ * b₃) • (a₃ * b₂) • (a₂ * b₁) • a₁ • e := by simp only [mul_smul]
  have h6 : (a₄ * b₃ - b₃ * a₄) • (a₃ * b₂ - b₂ * a₃) • (a₂ * b₁ - b₁ * a₂) • a₁ • e = 0 := by
    simpa only [mul_smul] using h4
  rw [h5, s1.1, s2.1, s3.1, h6, smul_zero]

/-- Assume `Levels lev` and `Letters lev S`. Let `x`, `y` be generic for `S`, with degrees `1`,
`-1`, and shift the components by these degrees. Let `x'`, `y'` be letters of degrees `1`, `-1` from
`S`, and `c` a word of degree zero in letters from `S`. Then `x y c x' y'` and `y x c y' x'` vanish
on `lev 2`. -/
private theorem same_direction (hlev : Levels lev) (hS : Letters lev S) {x y : A}
    (hx : Generic S x 1)
    (hy : Generic S y (-1)) (hxm : ∀ k, ∀ e ∈ lev k, x • e ∈ lev (k + 1))
    (hym : ∀ k, ∀ e ∈ lev k, y • e ∈ lev (k + -1)) {x' y' : A} (hx' : (x', 1) ∈ S)
    (hy' : (y', -1) ∈ S) (c : List (A × ℤ)) (hc : ∀ z ∈ c, z ∈ S) (hc0 : deg c = 0) {e : E}
    (he : e ∈ lev 2) :
    (x * y * wd c * (x' * y')) • e = 0 ∧ (y * x * wd c * (y' * x')) • e = 0 := by
  constructor
  · have h1 := generic_wd_letter hlev hS (Or.inr rfl) hy hym hx' (by simp)
      (e := y' • e) (hS.map _ hy' 2 e he) c hc hc0
    rw [show x * y * wd c * (x' * y') = x * ((y * wd c * x') * y') by noncomm_ring, mul_smul,
      mul_smul, h1, smul_zero]
  · have h1 := generic_wd_letter hlev hS (Or.inl rfl) hx hxm hy' rfl
      (e := x' • e) (hS.map _ hx' 2 e he) c hc hc0
    rw [show y * x * wd c * (y' * x') = y * ((x * wd c * y') * x') by noncomm_ring, mul_smul,
      mul_smul, h1, smul_zero]

/-- Under `Levels lev` and `Tower lev S₀ S₁ S₂ S₃`, applying expansions from stages one, two and
three in turn, separated by degree-zero words from `S₀`, gives zero on `lev 2`. -/
private theorem three_expansions_even (hlev : Levels lev) (h : Tower lev S₀ S₁ S₂ S₃) {t₁ t₂ t₃ : A}
    (h₁ : t₁ ∈ Expansions S₀ S₁) (h₂ : t₂ ∈ Expansions S₁ S₂) (h₃ : t₃ ∈ Expansions S₂ S₃)
    (c₁ c₂ : List (A × ℤ)) (hc₁ : ∀ z ∈ c₁, z ∈ S₀) (hc₂ : ∀ z ∈ c₂, z ∈ S₀) (hd₁ : deg c₁ = 0)
    (hd₂ : deg c₂ = 0) {e : E} (he : e ∈ lev 2) : (t₃ * wd c₂ * t₂ * wd c₁ * t₁) • e = 0 := by
  have hL := h.letters
  have h13 := h.h₁₂.trans h.h₂₃
  induction h₃ using AddSubgroup.closure_induction with
  | zero => simp only [zero_mul, zero_smul]
  | add a b _ _ ha hb => simp only [add_mul, add_smul, ha, hb, add_zero]
  | neg a _ ha => simp only [neg_mul, neg_smul, ha, neg_zero]
  | mem t₃ ht₃ =>
    obtain ⟨x₃, y₃, hx₃, hy₃, gx₃, gy₃, rfl⟩ := ht₃
    induction h₂ using AddSubgroup.closure_induction with
    | zero => simp only [zero_mul, mul_zero, zero_smul]
    | add a b _ _ ha hb => simp only [add_mul, mul_add, add_smul, ha, hb, add_zero]
    | neg a _ ha => simp only [neg_mul, mul_neg, neg_smul, ha, neg_zero]
    | mem t₂ ht₂ =>
      obtain ⟨x₂, y₂, hx₂, hy₂, gx₂, gy₂, rfl⟩ := ht₂
      induction h₁ using AddSubgroup.closure_induction with
      | zero => simp only [mul_zero, zero_smul]
      | add a b _ _ ha hb => simp only [mul_add, add_smul, ha, hb, add_zero]
      | neg a _ ha => simp only [mul_neg, neg_smul, ha, neg_zero]
      | mem t₁ ht₁ =>
        obtain ⟨x₁, y₁, hx₁, hy₁, -, -, rfl⟩ := ht₁
        have hL2 := hL.mono h.h₂₃
        have hL1 := hL.mono h13
        have h02 := h.h₀₁.trans h.h₁₂
        -- the words between the first and the third pair
        have hcU : ∀ z ∈ c₂ ++ [(y₂, (-1 : ℤ)), (x₂, 1)] ++ c₁, z ∈ S₂ := by
          intro z hz
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (hz | rfl | rfl) | hz
          exacts [h02 (hc₂ z hz), hy₂, hx₂, h02 (hc₁ z hz)]
        have hcD : ∀ z ∈ c₂ ++ [(x₂, (1 : ℤ)), (y₂, -1)] ++ c₁, z ∈ S₂ := by
          intro z hz
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (hz | rfl | rfl) | hz
          exacts [h02 (hc₂ z hz), hx₂, hy₂, h02 (hc₁ z hz)]
        have p31U := same_direction hlev hL2 gx₃ gy₃ (hL.map _ hx₃) (hL.map _ hy₃) (h.h₁₂ hx₁)
          (h.h₁₂ hy₁) _ hcU (by simp [hd₁, hd₂]) he
        have p31D := same_direction hlev hL2 gx₃ gy₃ (hL.map _ hx₃) (hL.map _ hy₃) (h.h₁₂ hx₁)
          (h.h₁₂ hy₁) _ hcD (by simp [hd₁, hd₂]) he
        have p21 := same_direction hlev hL1 gx₂ gy₂ (hL2.map _ hx₂) (hL2.map _ hy₂) hx₁ hy₁ c₁
          (fun z hz => h.h₀₁ (hc₁ z hz)) hd₁ he
        have eD : (wd c₁ * (x₁ * y₁)) • e ∈ lev 2 := by
          have h1 := wd_smul_mem hL1 (c₁ ++ [(x₁, 1), (y₁, -1)]) (by
            intro z hz
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | rfl | rfl
            exacts [h.h₀₁ (hc₁ z hz), hx₁, hy₁]) he
          simpa [hd₁] using h1
        have eU : (wd c₁ * (y₁ * x₁)) • e ∈ lev 2 := by
          have h1 := wd_smul_mem hL1 (c₁ ++ [(y₁, -1), (x₁, 1)]) (by
            intro z hz
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | rfl | rfl
            exacts [h.h₀₁ (hc₁ z hz), hy₁, hx₁]) he
          simpa [hd₁] using h1
        have p32 : ∀ f ∈ lev 2, _ := fun f hf => same_direction hlev hL2 gx₃ gy₃ (hL.map _ hx₃)
          (hL.map _ hy₃) hx₂ hy₂ c₂ (fun z hz => h02 (hc₂ z hz)) hd₂ hf
        have q1 := (p32 _ eD).1
        have q2 := (p32 _ eD).2
        have q3 := (p32 _ eU).1
        have q4 := (p32 _ eU).2
        have q5 := p31U.1
        have q6 := p31D.2
        have q7 := congrArg (fun v => (x₃ * y₃ * wd c₂) • v) p21.2
        have q8 := congrArg (fun v => (y₃ * x₃ * wd c₂) • v) p21.1
        simp only [← mul_smul] at q1 q2 q3 q4
        simp only [wd_append, wd_cons, wd_nil, mul_one] at q5 q6
        simp only [smul_zero, ← mul_smul] at q7 q8
        have h9 : (x₃ * y₃ - y₃ * x₃) * wd c₂ * (x₂ * y₂ - y₂ * x₂) * wd c₁ * (x₁ * y₁ - y₁ * x₁) =
            x₃ * y₃ * wd c₂ * (x₂ * y₂) * (wd c₁ * (x₁ * y₁)) -
            x₃ * y₃ * wd c₂ * (x₂ * y₂) * (wd c₁ * (y₁ * x₁)) -
            x₃ * y₃ * (wd c₂ * (y₂ * x₂) * wd c₁) * (x₁ * y₁) +
            x₃ * y₃ * wd c₂ * (y₂ * x₂ * wd c₁ * (y₁ * x₁)) -
            y₃ * x₃ * wd c₂ * (x₂ * y₂ * wd c₁ * (x₁ * y₁)) +
            y₃ * x₃ * (wd c₂ * (x₂ * y₂) * wd c₁) * (y₁ * x₁) +
            y₃ * x₃ * wd c₂ * (y₂ * x₂) * (wd c₁ * (x₁ * y₁)) -
            y₃ * x₃ * wd c₂ * (y₂ * x₂) * (wd c₁ * (y₁ * x₁)) := by noncomm_ring
        rw [h9]
        simp only [sub_smul, add_smul, q1, q2, q3, q4, q5, q6, q7, q8, sub_zero, add_zero]

/-- The additive subgroup generated by products of a degree-zero word from `S`, a commutator of
letters of degrees `1` and `-1` from `S`, and another degree-zero word from `S`. -/
private def OneComm (S : Set (A × ℤ)) : AddSubgroup A :=
  AddSubgroup.closure {t | ∃ c c' : List (A × ℤ), (∀ z ∈ c, z ∈ S) ∧ (∀ z ∈ c', z ∈ S) ∧ deg c = 0 ∧
    deg c' = 0 ∧ ∃ a b : A, (a, 1) ∈ S ∧ (b, -1) ∈ S ∧ t = wd c * (a * b - b * a) * wd c'}

/-- Under `Levels lev` and `Tower lev S₀ S₁ S₂ S₃`, a product of three elements of `OneComm S₀`
vanishes on `lev 2`. -/
private theorem three_oneComm (hlev : Levels lev) (h : Tower lev S₀ S₁ S₂ S₃) {t₁ t₂ t₃ : A}
    (h₁ : t₁ ∈ OneComm S₀) (h₂ : t₂ ∈ OneComm S₀) (h₃ : t₃ ∈ OneComm S₀) {e : E} (he : e ∈ lev 2) :
    (t₃ * t₂ * t₁) • e = 0 := by
  have hL0 := h.letters.mono ((h.h₀₁.trans h.h₁₂).trans h.h₂₃)
  induction h₃ using AddSubgroup.closure_induction with
  | zero => simp only [zero_mul, zero_smul]
  | add a b _ _ ha hb => simp only [add_mul, add_smul, ha, hb, add_zero]
  | neg a _ ha => simp only [neg_mul, neg_smul, ha, neg_zero]
  | mem t₃ ht₃ =>
    obtain ⟨c₃, c₃', -, hc₃', -, d₃', a₃, b₃, ha₃, hb₃, rfl⟩ := ht₃
    induction h₂ using AddSubgroup.closure_induction with
    | zero => simp only [zero_mul, mul_zero, zero_smul]
    | add a b _ _ ha hb => simp only [add_mul, mul_add, add_smul, ha, hb, add_zero]
    | neg a _ ha => simp only [neg_mul, mul_neg, neg_smul, ha, neg_zero]
    | mem t₂ ht₂ =>
      obtain ⟨c₂, c₂', hc₂, hc₂', d₂, d₂', a₂, b₂, ha₂, hb₂, rfl⟩ := ht₂
      induction h₁ using AddSubgroup.closure_induction with
      | zero => simp only [mul_zero, zero_smul]
      | add a b _ _ ha hb => simp only [mul_add, add_smul, ha, hb, add_zero]
      | neg a _ ha => simp only [mul_neg, neg_smul, ha, neg_zero]
      | mem t₁ ht₁ =>
        obtain ⟨c₁, c₁', hc₁, hc₁', d₁, d₁', a₁, b₁, ha₁, hb₁, rfl⟩ := ht₁
        have he' : wd c₁' • e ∈ lev 2 := by simpa [d₁'] using wd_smul_mem hL0 c₁' hc₁' he
        have h1 := three_expansions_even hlev h (h.exp₁ a₁ b₁ ha₁ hb₁) (h.exp₂ a₂ b₂ ha₂ hb₂)
          (h.exp₃ a₃ b₃ ha₃ hb₃) (c₂' ++ c₁) (c₃' ++ c₂) (by
            intro z hz
            rcases List.mem_append.mp hz with hz | hz
            exacts [hc₂' z hz, hc₁ z hz]) (by
            intro z hz
            rcases List.mem_append.mp hz with hz | hz
            exacts [hc₃' z hz, hc₂ z hz]) (by simp [d₂', d₁]) (by simp [d₃', d₂]) he'
        have h2 : wd c₃ * (a₃ * b₃ - b₃ * a₃) * wd c₃' * (wd c₂ * (a₂ * b₂ - b₂ * a₂) * wd c₂') *
            (wd c₁ * (a₁ * b₁ - b₁ * a₁) * wd c₁') =
            wd c₃ * ((a₃ * b₃ - b₃ * a₃) * wd (c₃' ++ c₂) * (a₂ * b₂ - b₂ * a₂) *
              wd (c₂' ++ c₁) * (a₁ * b₁ - b₁ * a₁) * wd c₁') := by
          simp only [wd_append, mul_assoc]
        rw [h2, mul_smul, mul_smul _ (wd c₁'), h1, smul_zero]

/-- Assume `Levels lev` and `Letters lev S`, and let `z`, `z'` be letters from `S`. Either `z' z`
vanishes on `lev 2`, or `z'` and `z` have opposite degrees and `z' z = b a + s` for letters `a`, `b`
of degrees `1`, `-1` from `S`, where `s` is zero or `a b - b a`. -/
private theorem pair_cases (hS : Letters lev S) (hlev : Levels lev) {z z' : A × ℤ} (hz : z ∈ S)
    (hz' : z' ∈ S) : (∀ e ∈ lev 2, (z'.1 * z.1) • e = 0) ∨ (deg [z', z] = 0 ∧
      ∃ a b s : A, (a, 1) ∈ S ∧ (b, -1) ∈ S ∧ (s = 0 ∨ s = a * b - b * a) ∧
        z'.1 * z.1 = b * a + s) := by
  obtain ⟨u, i⟩ := z
  obtain ⟨u', i'⟩ := z'
  have h1 := hS.sign _ hz
  have h2 := hS.sign _ hz'
  have h0 : i' + i = 2 ∨ i' + i = -2 → ∀ e ∈ lev 2, (u' * u) • e = 0 := fun hi e he => by
    have h := wd_smul_mem hS [(u', i'), (u, i)] (by
      intro z hz''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz''
      rcases hz'' with rfl | rfl
      exacts [hz', hz]) he
    rw [hlev.zero _ (by simp only [deg_cons, deg_nil]; omega)] at h
    simpa using h
  simp only at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl (h0 (Or.inl rfl))
  · exact Or.inr ⟨by simp, u, u', 0, hz, hz', Or.inl rfl, by simp⟩
  · exact Or.inr ⟨by simp, u', u, u' * u - u * u', hz', hz, Or.inr rfl, by simp⟩
  · exact Or.inl (h0 (Or.inr rfl))

/-- Under `Levels lev` and `Tower lev S₀ S₁ S₂ S₃`, for each `e ∈ lev 2`, a word of eight letters
from `S₀` sends `e` into `lev 2` and agrees on `e` with some element of `OneComm S₀`. -/
private theorem eight_letters (hlev : Levels lev) (h : Tower lev S₀ S₁ S₂ S₃) (l : List (A × ℤ))
    (hl : ∀ z ∈ l, z ∈ S₀) (h8 : l.length = 8) {e : E} (he : e ∈ lev 2) :
    wd l • e ∈ lev 2 ∧ ∃ t ∈ OneComm S₀, wd l • e = t • e := by
  have hL0 := h.letters.mono ((h.h₀₁.trans h.h₁₂).trans h.h₂₃)
  match l, h8, hl with
  | [z₄', z₄, z₃', z₃, z₂', z₂, z₁', z₁], _, hl =>
    have m : ∀ z ∈ [z₄', z₄, z₃', z₃, z₂', z₂, z₁', z₁], z ∈ S₀ := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at m
    obtain ⟨m4', m4, m3', m3, m2', m2, m1', m1⟩ := m
    have hw : wd [z₄', z₄, z₃', z₃, z₂', z₂, z₁', z₁] =
        z₄'.1 * z₄.1 * (z₃'.1 * z₃.1) * (z₂'.1 * z₂.1) * (z₁'.1 * z₁.1) := by
      simp only [wd_cons, wd_nil, mul_one, mul_assoc]
    have zero : wd [z₄', z₄, z₃', z₃, z₂', z₂, z₁', z₁] • e = 0 →
        wd [z₄', z₄, z₃', z₃, z₂', z₂, z₁', z₁] • e ∈ lev 2 ∧
          ∃ t ∈ OneComm S₀, wd [z₄', z₄, z₃', z₃, z₂', z₂, z₁', z₁] • e = t • e := fun h0 =>
      ⟨h0 ▸ zero_mem _, 0, zero_mem _, by rw [h0, zero_smul]⟩
    have two : ∀ {z' z : A × ℤ}, z' ∈ S₀ → z ∈ S₀ → deg [z', z] = 0 → ∀ f ∈ lev 2,
        (z'.1 * z.1) • f ∈ lev 2 := fun {z' z} hz' hz hd f hf => by
      have h1 := wd_smul_mem hL0 [z', z] (by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        exacts [hz', hz]) hf
      rw [hd, add_zero] at h1
      simpa using h1
    rcases pair_cases hL0 hlev m1 m1' with h1 | ⟨d1, a₁, b₁, s₁, ha₁, hb₁, hs₁, e₁⟩
    · exact zero (by rw [hw, mul_smul, h1 e he, smul_zero])
    have l1 := two m1' m1 d1 e he
    rcases pair_cases hL0 hlev m2 m2' with h2 | ⟨d2, a₂, b₂, s₂, ha₂, hb₂, hs₂, e₂⟩
    · exact zero (by rw [hw, mul_smul, mul_smul, h2 _ l1, smul_zero])
    have l2 := two m2' m2 d2 _ l1
    rcases pair_cases hL0 hlev m3 m3' with h3 | ⟨d3, a₃, b₃, s₃, ha₃, hb₃, hs₃, e₃⟩
    · exact zero (by rw [hw, mul_smul, mul_smul, mul_smul, h3 _ l2, smul_zero])
    have l3 := two m3' m3 d3 _ l2
    rcases pair_cases hL0 hlev m4 m4' with h4 | ⟨d4, a₄, b₄, s₄, ha₄, hb₄, hs₄, e₄⟩
    · exact zero (by rw [hw, mul_smul, mul_smul, mul_smul, h4 _ l3])
    have l4 := two m4' m4 d4 _ l3
    refine ⟨by rw [hw, mul_smul, mul_smul, mul_smul]; exact l4, ?_⟩
    have gen : ∀ (c c' : List (A × ℤ)), (∀ z ∈ c, z ∈ S₀) → (∀ z ∈ c', z ∈ S₀) → deg c = 0 →
        deg c' = 0 → ∀ {a b s : A}, (a, 1) ∈ S₀ → (b, -1) ∈ S₀ → (s = 0 ∨ s = a * b - b * a) →
          wd c * s * wd c' ∈ OneComm S₀ := by
      intro c c' hc hc' hd hd' a b s ha hb hs
      rcases hs with rfl | rfl
      · rw [mul_zero, zero_mul]
        exact zero_mem _
      · exact AddSubgroup.subset_closure ⟨c, c', hc, hc', hd, hd', a, b, ha, hb, rfl⟩
    have g4 := gen [] [z₃', z₃, z₂', z₂, z₁', z₁] (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨m3', m3, m2', m2, m1', m1⟩) rfl (by
      simp only [deg_cons, deg_nil] at d1 d2 d3 ⊢; omega) ha₄ hb₄ hs₄
    have g3 := gen [(b₄, -1), (a₄, 1)] [z₂', z₂, z₁', z₁] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hb₄, ha₄⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨m2', m2, m1', m1⟩) (by simp) (by
      simp only [deg_cons, deg_nil] at d1 d2 ⊢; omega) ha₃ hb₃ hs₃
    have g2 := gen [(b₄, -1), (a₄, 1), (b₃, -1), (a₃, 1)] [z₁', z₁] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hb₄, ha₄, hb₃, ha₃⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨m1', m1⟩) (by simp) d1 ha₂ hb₂ hs₂
    have g1 := gen [(b₄, -1), (a₄, 1), (b₃, -1), (a₃, 1), (b₂, -1), (a₂, 1)] [] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hb₄, ha₄, hb₃, ha₃, hb₂, ha₂⟩) (by simp) (by simp) rfl ha₁ hb₁ hs₁
    refine ⟨_, add_mem (add_mem (add_mem g4 g3) g2) g1, ?_⟩
    have hup := four_up hlev h ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ (b₄ := b₄) he
    rw [hw]
    simp only [wd_cons, wd_nil, mul_one, one_mul, ← mul_assoc]
    simp only [← mul_assoc] at e₁ e₂ e₃ e₄ hup
    have hsum : z₄'.1 * z₄.1 * z₃'.1 * z₃.1 * z₂'.1 * z₂.1 * z₁'.1 * z₁.1 =
        b₄ * a₄ * b₃ * a₃ * b₂ * a₂ * b₁ * a₁ +
          (s₄ * z₃'.1 * z₃.1 * z₂'.1 * z₂.1 * z₁'.1 * z₁.1 +
            b₄ * a₄ * s₃ * z₂'.1 * z₂.1 * z₁'.1 * z₁.1 +
            b₄ * a₄ * b₃ * a₃ * s₂ * z₁'.1 * z₁.1 + b₄ * a₄ * b₃ * a₃ * b₂ * a₂ * s₁) := by
      have k1 : z₄'.1 * z₄.1 * z₃'.1 * z₃.1 * z₂'.1 * z₂.1 * z₁'.1 * z₁.1 =
        z₄'.1 * z₄.1 * (z₃'.1 * z₃.1) * (z₂'.1 * z₂.1) * (z₁'.1 * z₁.1) := by simp only [mul_assoc]
      have k2 : s₄ * z₃'.1 * z₃.1 * z₂'.1 * z₂.1 * z₁'.1 * z₁.1 =
        s₄ * (z₃'.1 * z₃.1) * (z₂'.1 * z₂.1) * (z₁'.1 * z₁.1) := by simp only [mul_assoc]
      have k3 : b₄ * a₄ * s₃ * z₂'.1 * z₂.1 * z₁'.1 * z₁.1 =
        b₄ * a₄ * s₃ * (z₂'.1 * z₂.1) * (z₁'.1 * z₁.1) := by simp only [mul_assoc]
      have k4 : b₄ * a₄ * b₃ * a₃ * s₂ * z₁'.1 * z₁.1 =
        b₄ * a₄ * b₃ * a₃ * s₂ * (z₁'.1 * z₁.1) := by simp only [mul_assoc]
      rw [k1, k2, k3, k4, e₁, e₂, e₃, e₄]
      noncomm_ring
    rw [hsum, add_smul, hup, zero_add]

/-- **Long words vanish.** Under `Levels lev` and `Tower lev S₀ S₁ S₂ S₃`, every word of
twenty-four letters from `S₀` vanishes on `lev 2`. -/
theorem long_words (hlev : Levels lev) (h : Tower lev S₀ S₁ S₂ S₃) (l : List (A × ℤ))
    (hl : ∀ z ∈ l, z ∈ S₀) (h24 : l.length = 24) {e : E} (he : e ∈ lev 2) : wd l • e = 0 := by
  have hs : l = l.take 8 ++ ((l.drop 8).take 8 ++ (l.drop 8).drop 8) := by
    rw [List.take_append_drop, List.take_append_drop]
  have h1 : ∀ z ∈ l.take 8, z ∈ S₀ := fun z hz => hl z (List.mem_of_mem_take hz)
  have h2 : ∀ z ∈ (l.drop 8).take 8, z ∈ S₀ := fun z hz =>
    hl z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  have h3 : ∀ z ∈ (l.drop 8).drop 8, z ∈ S₀ := fun z hz =>
    hl z (List.mem_of_mem_drop (List.mem_of_mem_drop hz))
  obtain ⟨e₁, t₁, ht₁, k₁⟩ := eight_letters hlev h _ h3 (by simp [h24]) he
  obtain ⟨e₂, t₂, ht₂, k₂⟩ := eight_letters hlev h _ h2 (by simp [h24]) e₁
  obtain ⟨-, t₃, ht₃, k₃⟩ := eight_letters hlev h _ h1 (by simp [h24]) e₂
  rw [hs, wd_append, wd_append, mul_smul, mul_smul, k₃, k₂, k₁, ← mul_smul, ← mul_smul]
  exact three_oneComm hlev h ht₁ ht₂ ht₃ he

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.GradedWords
