/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Polynomial sequences in abelian groups and an induction principle for finite families

A sequence in an abelian group is polynomial of degree at most `e` when its `(e + 1)`-fold
differences vanish.

## Main definitions and results

* `IsPolySeq e g`: the sequence `g` is polynomial of degree at most `e`.
* `exists_isPolySeq_eval`: the values of an integer polynomial form a polynomial sequence.
* `reduce r Q`: the reduction of a family `Q` of sequences at a sequence `r`.
* `isPolySeq_family_induction`: a property of families of sequences that passes to subfamilies,
  holds for families of constant sequences, and passes from the reduction of a family at a
  nonconstant sequence to the family itself, holds for every finite family of polynomial sequences.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PolynomialAverages

variable {G : Type*} [AddCommGroup G]

/-- A sequence `g` in an abelian group is polynomial of degree at most `e`: it is constant when
`e = 0`, and for `e + 1` every difference sequence `fwdDiff h g : n ↦ g (n + h) - g n` is polynomial
of degree at most `e`. -/
def IsPolySeq {G : Type*} [AddCommGroup G] : ℕ → (ℕ → G) → Prop
  | 0, g => ∀ n, g n = g 0
  | e + 1, g => ∀ h, IsPolySeq e (fwdDiff h g)

private lemma isPolySeq_zero_iff {g : ℕ → G} : IsPolySeq 0 g ↔ ∀ n, g n = g 0 := Iff.rfl

private lemma isPolySeq_succ_iff {e : ℕ} {g : ℕ → G} :
    IsPolySeq (e + 1) g ↔ ∀ h, IsPolySeq e (fwdDiff h g) := Iff.rfl

namespace IsPolySeq

private lemma const (e : ℕ) (c : G) : IsPolySeq e fun _ => c := by
  induction e generalizing c with
  | zero => exact fun _ => rfl
  | succ e ih => intro h; simpa [fwdDiff] using ih 0

/-- The zero sequence in an abelian group is polynomial of degree at most `e` for every `e`. -/
lemma zero (e : ℕ) : IsPolySeq e (0 : ℕ → G) := const e 0

private lemma add {e : ℕ} {f g : ℕ → G} (hf : IsPolySeq e f) (hg : IsPolySeq e g) :
    IsPolySeq e (f + g) := by
  induction e generalizing f g with
  | zero => intro n; simp only [Pi.add_apply, hf n, hg n]
  | succ e ih =>
    intro h
    have := ih (hf h) (hg h)
    refine cast (congrArg (IsPolySeq e) ?_) this
    funext n
    simp only [fwdDiff, Pi.add_apply]
    abel

/-- If a sequence `f` in an abelian group is polynomial of degree at most `e`, then so is `-f`. -/
lemma neg {e : ℕ} {f : ℕ → G} (hf : IsPolySeq e f) : IsPolySeq e (-f) := by
  induction e generalizing f with
  | zero => intro n; simp only [Pi.neg_apply, hf n]
  | succ e ih =>
    intro h
    refine cast (congrArg (IsPolySeq e) ?_) (ih (hf h))
    funext n
    simp only [fwdDiff, Pi.neg_apply]
    abel

/-- If sequences `f` and `g` in an abelian group are polynomial of degree at most `e`, then so is
`f - g`. -/
lemma sub {e : ℕ} {f g : ℕ → G} (hf : IsPolySeq e f) (hg : IsPolySeq e g) :
    IsPolySeq e (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- A sequence in an abelian group that is polynomial of degree at most `e` is polynomial of degree
at most `e + 1`. -/
lemma succ {e : ℕ} {f : ℕ → G} (hf : IsPolySeq e f) : IsPolySeq (e + 1) f := by
  induction e generalizing f with
  | zero =>
    intro h n
    simp only [fwdDiff, hf (n + h), hf n, hf (0 + h)]
  | succ e ih => exact fun h => ih (hf h)

private lemma of_zero {f : ℕ → G} (hf : IsPolySeq 0 f) (e : ℕ) : IsPolySeq e f := by
  induction e with
  | zero => exact hf
  | succ e ih => exact ih.succ

/-- If a sequence `f` in an abelian group is polynomial of degree at most `e`, then so is the
shifted sequence `n ↦ f (n + h)` for every `h`. -/
lemma shift {e : ℕ} {f : ℕ → G} (hf : IsPolySeq e f) (h : ℕ) :
    IsPolySeq e fun n => f (n + h) := by
  induction e generalizing f with
  | zero => intro n; simp only [hf (n + h), hf (0 + h)]
  | succ e ih =>
    intro k
    refine cast (congrArg (IsPolySeq e) ?_) (ih (hf k))
    funext n
    simp only [fwdDiff, add_right_comm]

/-- If `e ≤ e'`, a sequence in an abelian group that is polynomial of degree at most `e` is
polynomial of degree at most `e'`. -/
lemma of_le {e e' : ℕ} (h : e ≤ e') {f : ℕ → G}
    (hf : IsPolySeq e f) : IsPolySeq e' f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ

/-- The image of a polynomial sequence under an additive map is polynomial. -/
lemma map {G' : Type*} [AddCommGroup G'] (φ : G →+ G') {e : ℕ}
    {g : ℕ → G} (hg : IsPolySeq e g) : IsPolySeq e fun n => φ (g n) := by
  induction e generalizing g with
  | zero => exact fun n => congrArg φ (hg n)
  | succ e ih =>
    intro h
    refine cast (congrArg (IsPolySeq e) ?_) (ih (hg h))
    funext n
    simp only [fwdDiff, map_sub]

/-- Multiplying a polynomial sequence of integers by `n` raises its degree by at most one. -/
lemma mul_natCast {e : ℕ} {f : ℕ → ℤ} (hf : IsPolySeq e f) :
    IsPolySeq (e + 1) fun n => f n * (n : ℤ) := by
  induction e generalizing f with
  | zero =>
    intro h n
    simp only [fwdDiff]
    rw [hf (n + h), hf n, hf (0 + h)]
    push_cast
    ring
  | succ e ih =>
    intro h
    have h1 := (ih (hf h)).add ((hf.shift h).map (AddMonoidHom.mulLeft (h : ℤ)))
    refine cast (congrArg (IsPolySeq (e + 1)) ?_) h1
    funext n
    simp only [fwdDiff, Pi.add_apply, AddMonoidHom.coe_mulLeft]
    push_cast
    ring

/-- Polynomiality of a sequence of functions is checked pointwise. -/
lemma pi_iff {ι : Type*} {e : ℕ} {f : ℕ → ι → G} :
    IsPolySeq e f ↔ ∀ i, IsPolySeq e fun n => f n i := by
  induction e generalizing f with
  | zero =>
    exact ⟨fun h i n => congrFun (h n) i, fun h n => funext fun i => h i n⟩
  | succ e ih =>
    constructor
    · intro h i k
      exact ih.1 (h k) i
    · intro h k
      exact ih.2 fun i => h i k

end IsPolySeq

/-- The values of an integer polynomial at the natural numbers form a polynomial sequence. -/
lemma exists_isPolySeq_eval (P : Polynomial ℤ) : ∃ e, IsPolySeq e fun n : ℕ => P.eval (n : ℤ) := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0, fun n => by simp⟩
  | add p q hp hq =>
    obtain ⟨e, he⟩ := hp
    obtain ⟨e', he'⟩ := hq
    refine ⟨max e e', ?_⟩
    have := (he.of_le (le_max_left e e')).add (he'.of_le (le_max_right e e'))
    refine cast (congrArg (IsPolySeq (max e e')) ?_) this
    funext n
    simp
  | monomial n a h =>
    obtain ⟨e, he⟩ := h
    refine ⟨e + 1, cast (congrArg (IsPolySeq (e + 1)) ?_) he.mul_natCast⟩
    funext m
    simp [pow_succ, mul_assoc]

/-- The constant family of copies of a sequence `g`, seen as a sequence of functions. -/
def liftSeq (g : ℕ → G) : ℕ → ℕ → G := fun n _ => g n

/-- The family of all shifts of a sequence `g`, seen as a sequence of functions of the shift. -/
def shiftSeq (g : ℕ → G) : ℕ → ℕ → G := fun n m => g (n + m)

private lemma liftSeq_add (f g : ℕ → G) : liftSeq (f + g) = liftSeq f + liftSeq g := rfl

private lemma liftSeq_sub (f g : ℕ → G) : liftSeq (f - g) = liftSeq f - liftSeq g := rfl

private lemma shiftSeq_sub (f g : ℕ → G) : shiftSeq (f - g) = shiftSeq f - shiftSeq g := rfl

private lemma liftSeq_zero : liftSeq (0 : ℕ → G) = 0 := rfl

private lemma isPolySeq_liftSeq {e : ℕ} {g : ℕ → G} : IsPolySeq e (liftSeq g) ↔ IsPolySeq e g := by
  rw [IsPolySeq.pi_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

private lemma IsPolySeq.shiftSeq {e : ℕ} {g : ℕ → G} (hg : IsPolySeq e g) :
    IsPolySeq e (shiftSeq g) :=
  IsPolySeq.pi_iff.2 fun m => hg.shift m

/-- Shifting a polynomial sequence changes it by a sequence of smaller degree. -/
lemma IsPolySeq.shiftSeq_sub_liftSeq {e : ℕ} {g : ℕ → G} (hg : IsPolySeq (e + 1) g) :
    IsPolySeq e (PolynomialAverages.shiftSeq g - liftSeq g) :=
  IsPolySeq.pi_iff.2 fun m => hg m

/-- The reduction of a family `Q` of sequences at a sequence `r`: for every member `q` of `Q`
that does not differ from `r` by a constant, it contains the constant family of copies of `q` and
the family `m ↦ (n ↦ (q - r) (n + m) + r n)`. -/
def reduce (r : ℕ → G) (Q : Set (ℕ → G)) : Set (ℕ → ℕ → G) :=
  {s | ∃ q ∈ Q, ¬ IsPolySeq 0 (q - r) ∧ (s = liftSeq q ∨ s = shiftSeq (q - r) + liftSeq r)}

private lemma finite_reduce (r : ℕ → G) {Q : Set (ℕ → G)} (hQ : Q.Finite) :
    (reduce r Q).Finite := by
  refine ((hQ.image liftSeq).union (hQ.image fun q => shiftSeq (q - r) + liftSeq r)).subset ?_
  rintro s ⟨q, hq, -, rfl | rfl⟩
  · exact Or.inl ⟨q, hq, rfl⟩
  · exact Or.inr ⟨q, hq, rfl⟩

/-- Every member of `Q` lies in one of the classes modulo sequences of degree at most `e` given by
`k` sequences of degree at most `e + 1`. -/
private def ClassesLE (e k : ℕ) (Q : Set (ℕ → G)) : Prop :=
  ∃ ρ : Fin k → ℕ → G, (∀ i, IsPolySeq (e + 1) (ρ i)) ∧ ∀ q ∈ Q, ∃ i, IsPolySeq e (q - ρ i)

private lemma ClassesLE.of_finite {e : ℕ} {Q : Set (ℕ → G)} (hQ : Q.Finite)
    (h : ∀ q ∈ Q, IsPolySeq (e + 1) q) : ∃ k, ClassesLE e k Q := by
  obtain ⟨k, ρ, hρ⟩ := Set.Finite.fin_embedding hQ
  refine ⟨k, ρ, fun i => h _ (hρ ▸ Set.mem_range_self i), fun q hq => ?_⟩
  obtain ⟨i, rfl⟩ : q ∈ Set.range ρ := hρ ▸ hq
  exact ⟨i, by simpa using IsPolySeq.zero e⟩

section Induction

/-- A property of families of sequences, over all abelian groups. -/
abbrev FamilyProp := ∀ (G : Type) [AddCommGroup G], Set (ℕ → G) → Prop

/-- A class of pairs of a family `S` containing the zero sequence and a sequence `p` such that, for
every `q` polynomial of degree at most `e`, the sequence `p + q` is not constant and the class
contains the pair of the reduction of `S` at `p + q` and of the constant family of copies of
`p + q`. -/
private structure IsReductionClosed (e : ℕ)
    (K : ∀ (G : Type) [AddCommGroup G], Set (ℕ → G) → (ℕ → G) → Prop) : Prop where
  zero_mem : ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K G S p → 0 ∈ S
  not_const : ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K G S p →
    ∀ q, IsPolySeq e q → ¬ IsPolySeq 0 (p + q)
  reduce : ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K G S p →
    ∀ q, IsPolySeq e q → K (ℕ → G) (reduce (p + q) S) (liftSeq (p + q))

variable {P : FamilyProp}

/-- Adding a finite translate of a family of small degree to families in a reduction closed class
preserves a property that passes from reductions to families. -/
private lemma isPolySeq_translate_induction
    (mono : ∀ (G : Type) [AddCommGroup G] (Q Q' : Set (ℕ → G)), Q ⊆ Q' → P G Q' → P G Q)
    (step : ∀ (G : Type) [AddCommGroup G] (Q : Set (ℕ → G)) (r : ℕ → G), 0 ∈ Q →
      ¬ IsPolySeq 0 r → P (ℕ → G) (reduce r Q) → P G Q)
    (e : ℕ) :
    ∀ K : ∀ (G : Type) [AddCommGroup G], Set (ℕ → G) → (ℕ → G) → Prop, IsReductionClosed e K →
      (∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K G S p → P G S) →
      ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K G S p →
      ∀ Q : Set (ℕ → G), Q.Finite → (∀ q ∈ Q, IsPolySeq e q) → P G (S ∪ (fun q => p + q) '' Q) := by
  induction e with
  | zero =>
    intro K hK hKP G _ S p hSp Q _ hQ
    rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
    · simpa using hKP G S p hSp
    · refine step G _ (p + q₀) (Or.inl (hK.zero_mem G S p hSp))
        (hK.not_const G S p hSp q₀ (hQ q₀ hq₀)) ?_
      refine mono _ _ _ ?_ (hKP _ _ _ (hK.reduce G S p hSp q₀ (hQ q₀ hq₀)))
      rintro s ⟨q, hq | ⟨q', hq', rfl⟩, h1, h2⟩
      · exact ⟨q, hq, h1, h2⟩
      · refine absurd ?_ h1
        have : p + q' - (p + q₀) = q' - q₀ := by abel
        simp only [this]
        exact (hQ q' hq').sub (hQ q₀ hq₀)
  | succ e ih =>
    intro K hK hKP
    -- induction on the number of classes modulo sequences of degree at most `e`
    have main : ∀ k : ℕ, ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K G S p →
        ∀ Q : Set (ℕ → G), Q.Finite → (∀ q ∈ Q, IsPolySeq (e + 1) q) → ClassesLE e k Q →
        P G (S ∪ (fun q => p + q) '' Q) := by
      intro k
      induction k with
      | zero =>
        intro G _ S p hSp Q _ _ hcl
        obtain ⟨ρ, -, hρ⟩ := hcl
        have hQ : Q = ∅ := Set.eq_empty_of_forall_notMem fun q hq => (hρ q hq).choose.elim0
        subst hQ
        simpa using hKP G S p hSp
      | succ k ihk =>
        intro G _ S p hSp Q hQfin hQ hcl
        obtain ⟨ρ, hρ, hρQ⟩ := hcl
        -- the new class of contexts
        let K' : ∀ (G : Type) [AddCommGroup G], Set (ℕ → G) → (ℕ → G) → Prop :=
          fun G _ S' p' => 0 ∈ S' ∧ ∃ (S : Set (ℕ → G)) (p : ℕ → G) (Q₁ : Set (ℕ → G))
            (p₁ : ℕ → G), K G S p ∧ Q₁.Finite ∧ (∀ q ∈ Q₁, IsPolySeq (e + 1) q) ∧
            ClassesLE e k Q₁ ∧ IsPolySeq (e + 1) p₁ ∧ S' ⊆ S ∪ (fun q => p + q) '' Q₁ ∧
            p' = p + p₁
        have hK' : IsReductionClosed e K' := by
          refine ⟨fun G _ S' p' h => h.1, ?_, ?_⟩
          · rintro G _ S' p' ⟨-, S, p, Q₁, p₁, hSp, -, -, -, hp₁, -, rfl⟩ q hq
            rw [add_assoc]
            exact hK.not_const G S p hSp _ (hp₁.add hq.succ)
          · rintro G _ S' p' ⟨h0, S, p, Q₁, p₁, hSp, hfin, hQ₁, hcl₁, hp₁, hsub, rfl⟩ q hq
            have hp₁q : IsPolySeq (e + 1) (p₁ + q) := hp₁.add hq.succ
            have hnc := hK.not_const G S p hSp _ hp₁q
            have hred := hK.reduce G S p hSp _ hp₁q
            rw [← add_assoc] at hnc hred
            refine ⟨⟨0, h0, ?_, Or.inl liftSeq_zero.symm⟩, _, _,
              (fun q₁ => liftSeq (q₁ - (p₁ + q))) '' Q₁ ∪
                (fun q₁ => shiftSeq (q₁ - (p₁ + q))) '' Q₁, 0, hred,
              (hfin.image _).union (hfin.image _), ?_, ?_, IsPolySeq.zero _, ?_, by simp⟩
            · intro h
              refine hnc ?_
              have := h.neg
              simpa using this
            · rintro s (⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
              · exact isPolySeq_liftSeq.2 ((hQ₁ q₁ hq₁).sub hp₁q)
              · exact ((hQ₁ q₁ hq₁).sub hp₁q).shiftSeq
            · obtain ⟨ρ', hρ', hρQ'⟩ := hcl₁
              refine ⟨fun i => liftSeq (ρ' i - (p₁ + q)), fun i =>
                isPolySeq_liftSeq.2 ((hρ' i).sub hp₁q), ?_⟩
              rintro s (⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
              · obtain ⟨i, hi⟩ := hρQ' q₁ hq₁
                refine ⟨i, ?_⟩
                have : liftSeq (q₁ - (p₁ + q)) - liftSeq (ρ' i - (p₁ + q))
                    = liftSeq (q₁ - ρ' i) := by
                  rw [← liftSeq_sub]; congr 1; abel
                simp only [this]
                exact isPolySeq_liftSeq.2 hi
              · obtain ⟨i, hi⟩ := hρQ' q₁ hq₁
                refine ⟨i, ?_⟩
                have : shiftSeq (q₁ - (p₁ + q)) - liftSeq (ρ' i - (p₁ + q))
                    = (shiftSeq (q₁ - (p₁ + q)) - liftSeq (q₁ - (p₁ + q))) +
                      liftSeq (q₁ - ρ' i) := by
                  have h2 : q₁ - ρ' i = (q₁ - (p₁ + q)) - (ρ' i - (p₁ + q)) := by abel
                  rw [h2, liftSeq_sub (q₁ - (p₁ + q))]; abel
                simp only [this]
                exact ((hQ₁ q₁ hq₁).sub hp₁q).shiftSeq_sub_liftSeq.add (isPolySeq_liftSeq.2 hi)
            · rintro s ⟨t, ht, hnt, hs⟩
              rcases hsub ht with htS | ⟨q₁, hq₁, rfl⟩
              · exact Or.inl ⟨t, htS, hnt, hs⟩
              · right
                rcases hs with rfl | rfl
                · refine ⟨_, Or.inl ⟨q₁, hq₁, rfl⟩, ?_⟩
                  simp only
                  rw [← liftSeq_add]; congr 1; abel
                · refine ⟨_, Or.inr ⟨q₁, hq₁, rfl⟩, ?_⟩
                  simp only
                  rw [add_comm]; congr 2; abel
        have hKP' : ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K' G S p →
            P G S := by
          rintro G _ S' p' ⟨-, S, p, Q₁, p₁, hSp, hfin, hQ₁, hcl₁, -, hsub, -⟩
          exact mono _ _ _ hsub (ihk G S p hSp Q₁ hfin hQ₁ hcl₁)
        -- split off the first class
        set Q₁ : Set (ℕ → G) := {q ∈ Q | ∃ i : Fin k, IsPolySeq e (q - ρ i.succ)} with hQ₁def
        set Q₂ : Set (ℕ → G) := (fun q => q - ρ 0) '' {q ∈ Q | IsPolySeq e (q - ρ 0)} with hQ₂def
        have hctx : K' G (S ∪ (fun q => p + q) '' Q₁) (p + ρ 0) :=
          ⟨Or.inl (hK.zero_mem G S p hSp), S, p, Q₁, ρ 0, hSp, hQfin.subset fun q hq => hq.1,
            fun q hq => hQ q hq.1, ⟨fun i => ρ i.succ, fun i => hρ _, fun q hq => hq.2⟩, hρ 0,
            subset_rfl, rfl⟩
        have := ih K' hK' hKP' G _ _ hctx Q₂ ((hQfin.subset (Set.sep_subset _ _)).image _) (by
          rintro s ⟨q, hq, rfl⟩
          exact hq.2)
        refine mono _ _ _ ?_ this
        rintro s (hs | ⟨q, hq, rfl⟩)
        · exact Or.inl (Or.inl hs)
        · obtain ⟨i, hi⟩ := hρQ q hq
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · refine Or.inr ⟨q - ρ 0, ⟨q, ⟨hq, hi⟩, rfl⟩, ?_⟩
            simp only
            abel
          · exact Or.inl (Or.inr ⟨q, ⟨hq, j, hi⟩, rfl⟩)
    intro G _ S p hSp Q hQfin hQ
    obtain ⟨k, hk⟩ := ClassesLE.of_finite hQfin hQ
    exact main k G S p hSp Q hQfin hQ hk

/-- **Induction principle for finite families of polynomial sequences.** Let `P` be a property of
families of sequences in abelian groups that passes to subfamilies, holds for families of constant
sequences, and holds for a family `Q` containing the zero sequence as soon as it holds for the
reduction of `Q` at some nonconstant sequence `r`. Then `P` holds for every finite family of
polynomial sequences. -/
theorem isPolySeq_family_induction
    (mono : ∀ (G : Type) [AddCommGroup G] (Q Q' : Set (ℕ → G)), Q ⊆ Q' → P G Q' → P G Q)
    (const : ∀ (G : Type) [AddCommGroup G] (Q : Set (ℕ → G)), (∀ q ∈ Q, IsPolySeq 0 q) → P G Q)
    (step : ∀ (G : Type) [AddCommGroup G] (Q : Set (ℕ → G)) (r : ℕ → G), 0 ∈ Q →
      ¬ IsPolySeq 0 r → P (ℕ → G) (reduce r Q) → P G Q)
    (e : ℕ) :
    ∀ (G : Type) [AddCommGroup G] (Q : Set (ℕ → G)), Q.Finite → (∀ q ∈ Q, IsPolySeq e q) →
      P G Q := by
  induction e with
  | zero => exact fun G _ Q _ hQ => const G Q hQ
  | succ e ih =>
    -- induction on the number of classes other than the class of zero
    have main : ∀ k : ℕ, ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)), S.Finite → 0 ∈ S →
        (∀ q ∈ S, IsPolySeq (e + 1) q) →
        (∃ ρ : Fin k → ℕ → G, (∀ i, IsPolySeq (e + 1) (ρ i)) ∧
          ∀ q ∈ S, IsPolySeq e q ∨ ∃ i, IsPolySeq e (q - ρ i)) → P G S := by
      intro k
      induction k with
      | zero =>
        rintro G _ S hfin - - ⟨ρ, -, hρ⟩
        exact ih G S hfin fun q hq => (hρ q hq).resolve_right fun ⟨i, _⟩ => i.elim0
      | succ k ihk =>
        rintro G _ S hfin h0 hS ⟨ρ, hρ, hρS⟩
        by_cases hp : IsPolySeq e (ρ 0)
        · refine ihk G S hfin h0 hS ⟨fun i => ρ i.succ, fun i => hρ _, fun q hq => ?_⟩
          rcases hρS q hq with h | ⟨i, hi⟩
          · exact Or.inl h
          · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · left
              have := hi.add hp
              simpa using this
            · exact Or.inr ⟨j, hi⟩
        · let K : ∀ (G : Type) [AddCommGroup G], Set (ℕ → G) → (ℕ → G) → Prop :=
            fun G _ S p => (S.Finite ∧ 0 ∈ S ∧ (∀ q ∈ S, IsPolySeq (e + 1) q) ∧
              ∃ ρ : Fin k → ℕ → G, (∀ i, IsPolySeq (e + 1) (ρ i)) ∧
                ∀ q ∈ S, IsPolySeq e q ∨ ∃ i, IsPolySeq e (q - ρ i)) ∧
              IsPolySeq (e + 1) p ∧ ¬ IsPolySeq e p
          have hK : IsReductionClosed e K := by
            have hnp : ∀ (G : Type) [AddCommGroup G] (p q : ℕ → G), ¬ IsPolySeq e p →
                IsPolySeq e q → ¬ IsPolySeq e (p + q) := by
              intro G _ p q hp hq h
              refine hp ?_
              have := h.sub hq
              simpa using this
            refine ⟨fun G _ S p h => h.1.2.1, ?_, ?_⟩
            · rintro G _ S p ⟨-, -, hp⟩ q hq h
              exact hnp G p q hp hq (h.of_zero e)
            · rintro G _ S p ⟨⟨hfin, h0, hS, ρ, hρ, hρS⟩, hp1, hp⟩ q hq
              have hr1 : IsPolySeq (e + 1) (p + q) := hp1.add hq.succ
              have hr : ¬ IsPolySeq e (p + q) := hnp G p q hp hq
              have hdiff : ∀ s ∈ S, shiftSeq (s - (p + q)) + liftSeq (p + q) =
                  (shiftSeq (s - (p + q)) - liftSeq (s - (p + q))) + liftSeq s := by
                intro s _
                rw [liftSeq_sub s]; abel
              have hdeg : ∀ s ∈ S,
                  IsPolySeq e (shiftSeq (s - (p + q)) - liftSeq (s - (p + q))) := fun s hs =>
                ((hS s hs).sub hr1).shiftSeq_sub_liftSeq
              refine ⟨⟨finite_reduce _ hfin, ⟨0, h0, ?_, Or.inl liftSeq_zero.symm⟩, ?_,
                fun i => liftSeq (ρ i), fun i => isPolySeq_liftSeq.2 (hρ i), ?_⟩,
                isPolySeq_liftSeq.2 hr1, fun h => hr (isPolySeq_liftSeq.1 h)⟩
              · intro h
                refine hr ((?_ : IsPolySeq 0 (p + q)).of_zero e)
                simpa using h.neg
              · rintro s ⟨t, ht, -, rfl | rfl⟩
                · exact isPolySeq_liftSeq.2 (hS t ht)
                · rw [hdiff t ht]
                  exact (hdeg t ht).succ.add (isPolySeq_liftSeq.2 (hS t ht))
              · rintro s ⟨t, ht, -, rfl | rfl⟩
                · rcases hρS t ht with h | ⟨i, hi⟩
                  · exact Or.inl (isPolySeq_liftSeq.2 h)
                  · refine Or.inr ⟨i, ?_⟩
                    rw [← liftSeq_sub]
                    exact isPolySeq_liftSeq.2 hi
                · rw [hdiff t ht]
                  rcases hρS t ht with h | ⟨i, hi⟩
                  · exact Or.inl ((hdeg t ht).add (isPolySeq_liftSeq.2 h))
                  · refine Or.inr ⟨i, ?_⟩
                    rw [add_sub_assoc, ← liftSeq_sub]
                    exact (hdeg t ht).add (isPolySeq_liftSeq.2 hi)
          have hKP : ∀ (G : Type) [AddCommGroup G] (S : Set (ℕ → G)) (p : ℕ → G), K G S p →
              P G S := by
            rintro G _ S p ⟨⟨hfin, h0, hS, hρ⟩, -⟩
            exact ihk G S hfin h0 hS hρ
          have hctx : K G {q ∈ S | IsPolySeq e q ∨ ∃ i : Fin k, IsPolySeq e (q - ρ i.succ)}
              (ρ 0) :=
            ⟨⟨hfin.subset fun q hq => hq.1, ⟨h0, Or.inl (IsPolySeq.zero e)⟩, fun q hq => hS q hq.1,
              fun i => ρ i.succ, fun i => hρ _, fun q hq => hq.2⟩, hρ 0, hp⟩
          have := isPolySeq_translate_induction mono step e K hK hKP G _ _ hctx
            ((fun q => q - ρ 0) '' {q ∈ S | IsPolySeq e (q - ρ 0)})
            ((hfin.subset (Set.sep_subset _ _)).image _) (by
              rintro s ⟨q, hq, rfl⟩
              exact hq.2)
          refine mono _ _ _ ?_ this
          intro q hq
          rcases hρS q hq with h | ⟨i, hi⟩
          · exact Or.inl ⟨hq, Or.inl h⟩
          · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · refine Or.inr ⟨q - ρ 0, ⟨q, ⟨hq, hi⟩, rfl⟩, ?_⟩
              simp only
              abel
            · exact Or.inl ⟨hq, Or.inr ⟨j, hi⟩⟩
    intro G _ Q hfin hQ
    have hfin' : (insert 0 Q).Finite := hfin.insert 0
    have hQ' : ∀ q ∈ insert 0 Q, IsPolySeq (e + 1) q := by
      rintro q (rfl | hq)
      · exact IsPolySeq.zero _
      · exact hQ q hq
    obtain ⟨k, ρ, hρ, hρQ⟩ := ClassesLE.of_finite hfin' hQ'
    exact mono _ _ _ (Set.subset_insert 0 Q)
      (main k G _ hfin' (Set.mem_insert 0 Q) hQ' ⟨ρ, hρ, fun q hq => Or.inr (hρQ q hq)⟩)

end Induction

end MathlibExt.Dynamics.PolynomialAverages
