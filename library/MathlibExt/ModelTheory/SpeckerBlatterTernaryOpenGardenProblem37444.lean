/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Failure of the ternary Specker-Blatter theorem (Open Problem Garden 37444)

For a first-order sentence `φ` let `f_φ(n)` count the labelled models of `φ` on `{0, …, n - 1}`.
Specker and Blatter showed that for unary and binary relation symbols, `f_φ(n)` is ultimately
periodic modulo every `m`. Open Problem Garden 37444 asks whether this holds for ternary relations.

## Main result

* `speckerBlatterTernary_refuted`: some first-order sentence with a single ternary relation symbol
  has a counting function that is not ultimately periodic modulo 2.

## Formalisation choices

* The sentences are those of a Mathlib `FirstOrder.Language` with one ternary relation symbol and
  no function symbols; `FirstOrder` sentences come with equality. First-order definable classes are
  monadic second-order definable, so this is the strongest form of the failure.
* `specCount φ n` counts relations `A ⊆ [n]³` with `([n], A) ⊨ φ` on `Fin n`, so it counts
  labelled structures.
* `UltimatelyPeriodicMod s m` asks for a period `p ≥ 1` such that `s (n + p) ≡ s n (mod m)` for all
  large `n`. This is equivalent to Fischer and Makowsky's condition that `s` satisfies a linear
  recurrence modulo `m`.

## Proof

The proof uses its own construction, not Fischer and Makowsky's. The sentence describes a total
preorder whose classes are blocks of sizes 1, 2, 4, …, where each earlier block picks one binary
refinement on each later block. Its models exist only when `n = 2 ^ k - 1`. At those sizes, the
only model fixed by rotating every block by one place is a canonical one. Rotation by `2 ^ i` is an
involution on the models fixed by rotation by `2 ^ (i + 1)`, so induction on `i` shows the count
is odd. A positive period would then send some `2 ^ k - 1` to a size with no models.

## References

* Open Problem Garden, Blatter-Specker Theorem for ternary relations (node 37444; J. A. Makowsky),
  http://www.openproblemgarden.org/op/blatter_specker_theorem_for_ternary_relations.
* UnsolvedMath record UM-00003340 (`OPG-37444`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
* E. Fischer and J. A. Makowsky, Extensions and limits of the Specker-Blatter theorem, J. Symb.
  Log. 89 (2024), 1284-1312, doi:10.1017/jsl.2024.17.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.SpeckerBlatterTernaryOpenGardenProblem37444Wanted

open FirstOrder FirstOrder.Language

/-- The relation symbols of the vocabulary with one ternary relation symbol `R`. -/
inductive TernaryRel : ℕ → Type
  | R : TernaryRel 3

/-- The first-order language with a single ternary relation symbol and no function symbols. -/
def ternaryLanguage : Language := ⟨fun _ => Empty, TernaryRel⟩

/-- The structure on `Fin n` interpreting the ternary symbol as the relation `A ⊆ [n]³`. -/
abbrev ternaryStructure {n : ℕ} (A : Set (Fin n × Fin n × Fin n)) :
    ternaryLanguage.Structure (Fin n) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {_} r xs => match r with
    | .R => (xs 0, xs 1, xs 2) ∈ A

/-- `f_φ(n)`: the number of relations `A ⊆ [n]³` such that `([n], A)` satisfies the sentence `φ`,
i.e. the number of labelled structures on `{0, …, n - 1}` in the class defined by `φ`. -/
noncomputable def specCount (φ : ternaryLanguage.Sentence) (n : ℕ) : ℕ :=
  Nat.card {A : Set (Fin n × Fin n × Fin n) //
    @Sentence.Realize ternaryLanguage (Fin n) (ternaryStructure A) φ}

/-- The sequence `s` is ultimately periodic modulo `m`. -/
def UltimatelyPeriodicMod (s : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n, N ≤ n → s (n + p) % m = s n % m

/-- The Specker-Blatter theorem for one ternary relation, restricted to first-order definable
classes: for every first-order sentence `φ` in the language of one ternary relation and every
`m ≥ 1`, the counting function `f_φ` is ultimately periodic modulo `m`. -/
def speckerBlatterTernary : Prop :=
  ∀ (φ : ternaryLanguage.Sentence) (m : ℕ), 0 < m → UltimatelyPeriodicMod (specCount φ) m

section Helpers

variable {X Y : Type}

private abbrev Tri (X : Type) := X → X → X → Prop

private def Below (r : Tri X) (x y : X) := r x y y

private def Next (r : Tri X) (x y : X) :=
  ¬ Below r y x ∧ ∀ z, Below r z x ∨ Below r y z

-- The diagonal gives a total preorder. At rank i, the rows partition each block
-- of rank j ≥ i. The first partition is indiscrete and the last is discrete.
-- The final clause expresses a split into two classes at consecutive ranks.
private def Good (r : Tri X) :=
  (∀ x y, Below r x y ∨ Below r y x) ∧
  (∀ x y z, Below r x y → Below r y z → Below r x z) ∧
  (∀ x y z, r x y z → Below r y z ∧ Below r z y ∧ Below r x y) ∧
  (∀ x y z w, Below r x y → Below r y x → r x z w → r y z w) ∧
  (∀ x y z w, r x y z → (r x y w ↔ r x z w)) ∧
  (∀ x y z, (∀ w, Below r x w) → Below r y z → Below r z y → r x y z) ∧
  (∀ x y z, Below r y x → r x y z → y = z) ∧
  (∀ x y z, Next r x y → Below r y z → ∃ w, r x z w ∧ ¬r y z w ∧
    ∀ u, r x z u ↔ r y z u ∨ r y w u)

private abbrev BF := ternaryLanguage.BoundedFormula Empty
private def atom {n} (i j k : Fin n) : BF n :=
  Relations.boundedFormula (L := ternaryLanguage) TernaryRel.R
    ![.var (.inr i), .var (.inr j), .var (.inr k)]

private def leF {n} (i j : Fin n) : BF n := atom i j j

open BoundedFormula in
private def sentence : ternaryLanguage.Sentence :=
  (all (all (leF 0 1 ⊔ leF 1 0))) ⊓
  (all (all (all ((leF 0 1).imp ((leF 1 2).imp (leF 0 2)))))) ⊓
  (all (all (all ((atom 0 1 2).imp (leF 1 2 ⊓ (leF 2 1 ⊓ leF 0 1)))))) ⊓
  (all (all (all (all ((leF 0 1).imp ((leF 1 0).imp
    ((atom 0 2 3).imp (atom 1 2 3)))))))) ⊓
  (all (all (all (all ((atom 0 1 2).imp ((atom 0 1 3).iff (atom 0 2 3))))))) ⊓
  (all (all (all ((all (leF 0 3)).imp ((leF 1 2).imp
    ((leF 2 1).imp (atom 0 1 2))))))) ⊓
  (all (all (all ((leF 1 0).imp ((atom 0 1 2).imp
    (Term.bdEqual (.var (.inr 1)) (.var (.inr 2)))))))) ⊓
  (all (all (all (((leF 1 0).not ⊓ all (leF 3 0 ⊔ leF 1 3)).imp
    ((leF 1 2).imp (BoundedFormula.ex (atom 0 2 3 ⊓ ((atom 1 2 3).not ⊓
      all ((atom 0 2 4).iff (atom 1 2 4 ⊔ atom 1 3 4))))))))))

private def unpack {n} (A : Set (Fin n × Fin n × Fin n)) : Tri (Fin n) :=
  fun x y z => (x, y, z) ∈ A

private lemma semantics {n} (A : Set (Fin n × Fin n × Fin n)) :
    @Sentence.Realize ternaryLanguage (Fin n) (ternaryStructure A) sentence ↔ Good (unpack A) := by
  let _ := ternaryStructure A
  unfold Sentence.Realize Formula.Realize sentence leF
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_sup, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    and_assoc]
  rfl

private lemma pull (e : X ≃ Y) (r : Tri Y) :
    Good (fun x y z => r (e x) (e y) (e z)) ↔ Good r := by
  unfold Good Next Below
  simp only [← e.forall_congr_right, ← e.exists_congr_right, e.injective.eq_iff]

private structure Ranking (r : Tri X) (k : ℕ) (f : X → Fin k) : Prop where
  onto : Function.Surjective f
  le : ∀ x y, Below r x y ↔ f x ≤ f y

open Finset

private lemma ranked [Finite X] {r : Tri X} (h : Good r) :
    ∃ k, ∃ f : X → Fin k, Ranking r k f := by
  classical
  let _ := Fintype.ofFinite X
  let s := fun x => univ.filter (fun y => Below r y x)
  let g := fun x => (s x).card
  have hg : ∀ x y, Below r x y ↔ g x ≤ g y := by
    intro x y
    constructor
    · intro a
      exact card_le_card (monotone_filter_right _ fun z _ hz => h.2.1 z x y hz a)
    · contrapose!
      intro a
      have b := (h.1 x y).resolve_left a
      apply card_lt_card
      refine ⟨monotone_filter_right _ (fun z _ hz => h.2.1 z y x hz b), ?_⟩
      intro c
      exact a (mem_filter.mp (c (mem_filter.mpr ⟨mem_univ x, (h.1 x x).elim id id⟩))).2
  let t := univ.image g
  let e := (t.orderIsoOfFin rfl).symm
  let v : X → t := fun x => ⟨g x, mem_image_of_mem g (mem_univ x)⟩
  refine ⟨t.card, e ∘ v, e.surjective.comp ?_, fun x y => (hg x y).trans ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨x, _, hx⟩ := mem_image.mp ha
    exact ⟨x, Subtype.ext hx⟩
  · exact (e.le_iff_le (x := v x) (y := v y)).symm

variable {k : ℕ} {f : X → Fin k}

private lemma limits {r : Tri X} (h : Good r) (a : Ranking r k f) {x y z} (b : r x y z) :
    f y = f z ∧ f x ≤ f y := by
  obtain ⟨u, v, w⟩ := h.2.2.1 x y z b
  exact ⟨le_antisymm ((a.le _ _).mp u) ((a.le _ _).mp v), (a.le _ _).mp w⟩

private lemma nextRank {r : Tri X} (a : Ranking r k f) {x y} :
    Next r x y ↔ (f y).val = (f x).val + 1 := by
  unfold Next
  simp only [a.le]
  constructor
  · rintro ⟨b, c⟩
    obtain ⟨z, hz⟩ := a.onto ⟨(f x).val + 1, by omega⟩
    specialize c z
    have hzv : (f z).val = (f x).val + 1 := by rw [hz]
    omega
  · intro b
    exact ⟨by omega, fun z => by omega⟩

open scoped Classical in
private lemma rowCard [Fintype X] {r : Tri X} (h : Good r) (a : Ranking r k f)
    (x y : X) (b : f x ≤ f y) :
    (univ.filter (r x y)).card = 2 ^ ((f y).val - (f x).val) := by
  by_cases c : f y ≤ f x
  · have eq : univ.filter (r x y) = {y} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun d => (h.2.2.2.2.2.2.1 x y z ((a.le _ _).mpr c) d).symm,
        fun d => d.symm ▸ (show r x y y from (a.le _ _).mpr b)⟩
    rw [eq, card_singleton, Nat.sub_eq_zero_of_le c, pow_zero]
  obtain ⟨v, hv⟩ := a.onto ⟨(f x).val + 1, by omega⟩
  have hvv : (f v).val = (f x).val + 1 := by rw [hv]
  have nv := (nextRank a (x := x) (y := v)).mpr (by rw [hv])
  obtain ⟨w, hw, hn, hu⟩ := h.2.2.2.2.2.2.2 x v y nv ((a.le _ _).mpr (by omega))
  have ew := (limits h a hw).1
  have eq : univ.filter (r x y) = univ.filter (r v y) ∪ univ.filter (r v w) := by
    ext u
    simp [hu]
  have dis : Disjoint (univ.filter (r v y)) (univ.filter (r v w)) := by
    apply disjoint_left.mpr
    intro u hy hw'
    have t := h.2.2.2.2.1
    exact hn ((t v y u w (mem_filter.mp hy).2).mpr
      ((t v w u w (mem_filter.mp hw').2).mp ((a.le _ _).mpr (by omega))))
  rw [eq, card_union_of_disjoint dis, rowCard h a v y (by omega),
    rowCard h a v w (by omega), ← ew, ← Nat.mul_two, ← pow_succ]
  congr 1
  omega
termination_by (f y).val - (f x).val
decreasing_by all_goals omega

private lemma blockCard [Fintype X] {r : Tri X} (h : Good r) (a : Ranking r k f) (i : Fin k) :
    (univ.filter fun y => f y = i).card = 2 ^ i.val := by
  classical
  obtain ⟨x, hx⟩ := a.onto ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hxv : (f x).val = 0 := by rw [hx]
  obtain ⟨y, hy⟩ := a.onto i
  have eq : (univ.filter fun z => f z = i) = univ.filter (r x y) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz => h.2.2.2.2.2.1 x y z (fun w => (a.le _ _).mpr (by omega))
      ((a.le _ _).mpr (by omega)) ((a.le _ _).mpr (by omega)),
      fun d => (limits h a d).1.symm.trans hy⟩
  rw [eq, rowCard h a x y (by omega), hx, hy]
  simp

private lemma geom (k : ℕ) : (∑ i : Fin k, 2 ^ i.val : ℕ) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma size [Fintype X] {r : Tri X} (h : Good r) (a : Ranking r k f) :
    Fintype.card X + 1 = 2 ^ k := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ)
    (fun _ _ => mem_univ _)]
  simp_rw [blockCard h a]
  exact geom k

private abbrev Blocks (k : ℕ) := Σ i : Fin k, Fin (2 ^ i.val)

private def pt (i : Fin k) (m : ℕ) : Blocks k :=
  ⟨i, m % 2 ^ i.val, Nat.mod_lt _ (pow_pos (by decide) _)⟩

private lemma reprPt (x : Blocks k) : pt x.1 x.2.val = x := by
  simp [pt, Nat.mod_eq_of_lt x.2.isLt]

private lemma ptEq (i : Fin k) (m n : ℕ) :
    pt i m = pt i n ↔ m ≡ n [MOD 2 ^ i.val] := by
  simp [pt, Fin.ext_iff, Nat.ModEq]

-- In block j, the classes at rank i are the residues modulo 2^i.
private def canonical : Tri (Blocks k) := fun x y z =>
  y.1 = z.1 ∧ x.1 ≤ y.1 ∧ y.2.val ≡ z.2.val [MOD 2 ^ x.1.val]

private lemma canonPt (x : Blocks k) (i : Fin k) (b : x.1 ≤ i) (m n : ℕ) :
    canonical x (pt i m) (pt i n) ↔ m ≡ n [MOD 2 ^ x.1.val] := by
  have d : 2 ^ x.1.val ∣ (2 ^ i.val : ℕ) := pow_dvd_pow _ b
  simp [canonical, pt, b, Nat.ModEq, Nat.mod_mod_of_dvd _ d]

private lemma canonRank : Ranking (canonical (k := k)) k Sigma.fst :=
  ⟨fun i => ⟨pt i 0, rfl⟩, fun x y => by simp [Below, canonical, Nat.ModEq]⟩

private lemma splitMod {d m n : ℕ} (h : m ≡ n [MOD d]) :
    m ≡ n [MOD d * 2] ∨ m + d ≡ n [MOD d * 2] := by
  obtain ⟨t, ht⟩ := h.dvd
  have par : t = t / 2 + t / 2 ∨ t = 2 * (t / 2) + 1 := by omega
  let s := t / 2
  rcases par with hs | hs
  · left
    apply Nat.modEq_of_dvd
    refine ⟨s, ?_⟩
    rw [ht, hs, Nat.cast_mul, Nat.cast_ofNat, ← two_mul, mul_assoc]
  · right
    apply Nat.modEq_of_dvd
    refine ⟨s, ?_⟩
    rw [Nat.cast_add, ← sub_sub, ht, hs, mul_add, mul_one, add_sub_cancel_right,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

private lemma canonGood : Good (canonical (k := k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [canonRank.le]
    exact fun _ _ => le_total _ _
  · simp only [canonRank.le]
    exact fun _ _ _ => le_trans
  · simp only [canonRank.le]
    exact fun _ _ _ h => ⟨h.1.le, h.1.ge, h.2.1⟩
  · simp only [canonRank.le]
    intro x y z w a b
    unfold canonical
    rw [le_antisymm a b]
    exact id
  · intro x y z w h
    unfold canonical
    constructor
    · exact fun t => ⟨h.1.symm.trans t.1, h.2.1.trans h.1.le, h.2.2.symm.trans t.2.2⟩
    · exact fun t => ⟨h.1.trans t.1, h.2.1, h.2.2.trans t.2.2⟩
  · simp only [canonRank.le]
    intro x y z a b c
    have hx := a (pt ⟨0, Nat.zero_lt_of_lt x.1.isLt⟩ 0)
    have hx' : x.1.val = 0 := Nat.eq_zero_of_le_zero hx
    exact ⟨le_antisymm b c, a y, by rw [hx', pow_zero]; exact Nat.modEq_one⟩
  · simp only [canonRank.le]
    intro x y z a h
    have b := h.2.2.of_dvd (pow_dvd_pow 2 (show y.1.val ≤ x.1.val from a))
    have e := (ptEq y.1 _ _).mpr b
    rw [reprPt y, h.1, reprPt z] at e
    exact e
  · simp only [nextRank canonRank, canonRank.le]
    intro x y z a b
    let d := 2 ^ x.1.val
    have c : x.1 ≤ z.1 := by omega
    let m := z.2.val
    have ez : z = pt z.1 m := (reprPt z).symm
    refine ⟨pt z.1 (m + d), ?_, ?_, fun u => ?_⟩
    · conv => arg 2; rw [ez]
      exact (canonPt x _ c _ _).mpr (Nat.left_modEq_add_iff.mpr dvd_rfl)
    · intro h
      have hh := (canonPt y _ b m (m + d)).mp (by rwa [← ez])
      rw [a, pow_succ, Nat.left_modEq_add_iff] at hh
      have := Nat.le_of_dvd (show 0 < d by exact pow_pos (by decide) _) hh
      have hd : 0 < d := pow_pos (by decide) _
      change d * 2 ≤ d at this
      omega
    · by_cases e : z.1 = u.1
      · have eu : u = pt z.1 u.2.val := by rw [e, reprPt]
        conv => lhs; arg 2; rw [ez]
        conv => rhs; lhs; arg 2; rw [ez]
        conv => arg 1; arg 3; rw [eu]
        conv => rhs; lhs; arg 3; rw [eu]
        conv => rhs; rhs; arg 3; rw [eu]
        rw [canonPt x _ c, canonPt y _ b, canonPt y _ b, a, pow_succ]
        exact ⟨splitMod, fun h => h.elim (Nat.ModEq.of_dvd (dvd_mul_right _ _))
          (fun t => (Nat.left_modEq_add_iff.mpr (dvd_refl d)).trans
            (t.of_dvd (dvd_mul_right _ _)))⟩
      · simp [canonical, pt, e]

private def shift (d : ℕ) (x : Blocks k) := pt x.1 (x.2.val + d)

private lemma shiftPt (i : Fin k) (m d : ℕ) : shift d (pt i m) = pt i (m + d) :=
  (ptEq i _ _).mpr (Nat.ModEq.add_right d (by simp [pt, Nat.ModEq]))

private lemma shiftAdd (x : Blocks k) (m n : ℕ) :
    shift n (shift m x) = shift (m + n) x := by
  unfold shift
  exact (shiftPt x.1 (x.2.val + m) n).trans (by rw [Nat.add_assoc])

private lemma shiftZero (x : Blocks k) : shift 0 x = x := reprPt x

private lemma shiftPow (x : Blocks k) : shift (2 ^ k) x = x := by
  exact ((ptEq x.1 _ _).mpr (Nat.add_modEq_left_iff.mpr
    (pow_dvd_pow _ x.1.isLt.le))).trans (reprPt x)

private lemma canonShift (d : ℕ) (x y z : Blocks k) :
    canonical (shift d x) (shift d y) (shift d z) ↔ canonical x y z := by
  change (y.1 = z.1 ∧ x.1 ≤ y.1 ∧ (y.2.val + d) % 2 ^ y.1.val ≡
    (z.2.val + d) % 2 ^ z.1.val [MOD 2 ^ x.1.val]) ↔ _
  refine and_congr_right fun e => and_congr_right fun b => ?_
  have dy := pow_dvd_pow 2 (show x.1.val ≤ y.1.val from b)
  have dz := pow_dvd_pow 2 (show x.1.val ≤ z.1.val from b.trans e.le)
  unfold Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ dy, Nat.mod_mod_of_dvd _ dz]
  exact ⟨Nat.ModEq.add_right_cancel' d, Nat.ModEq.add_right d⟩

private def Fixed (r : Tri (Blocks k)) :=
  ∀ d x y z, r (shift d x) (shift d y) (shift d z) ↔ r x y z

private lemma rankShift {r : Tri (Blocks k)} (hr : Fixed r)
    {g : Blocks k → Fin k} (a : Ranking r k g) (x : Blocks k) (d : ℕ) :
    g (shift d x) = g x := by
  have step (u v : Blocks k) (n : ℕ) :
      g (shift n u) < g (shift n v) ↔ g u < g v := by
    rw [← not_le, ← not_le, ← a.le, ← a.le]
    exact not_congr (hr n v u u)
  have aux (u : Blocks k) (m : ℕ) : g u ≤ g (shift m u) := by
    by_contra! b
    have dec (n : ℕ) : (g (shift (m * n) u)).val + n ≤ (g u).val := by
      induction n with
      | zero => simp [shiftZero]
      | succ n ih =>
        have t := (step (shift m u) u (m * n)).mpr b
        rw [shiftAdd, Nat.add_comm m] at t
        rw [Nat.mul_succ]
        omega
    specialize dec k
    omega
  refine le_antisymm ?_ (aux x d)
  have rev : shift (d * (2 ^ k - 1)) (shift d x) = x := by
    rw [shiftAdd, Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel Nat.one_le_two_pow]
    exact ((ptEq x.1 _ _).mpr (Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_right (pow_dvd_pow _ x.1.isLt.le) d))).trans (reprPt x)
  simpa only [rev] using aux (shift d x) (d * (2 ^ k - 1))

-- A shift orbit lies in one rank. Comparing sizes shows that the resulting
-- surjection on ranks never decreases a rank, so it fixes every rank.
private lemma actualRank {r : Tri (Blocks k)} (h : Good r) (hr : Fixed r)
    {g : Blocks k → Fin k} (a : Ranking r k g) (x : Blocks k) : g x = x.1 := by
  classical
  let p := fun i : Fin k => g (pt i 0)
  have eq (y : Blocks k) : g y = p y.1 := by
    have b := rankShift hr a (pt y.1 0) y.2.val
    rwa [shiftPt, zero_add, reprPt] at b
  have sur : Function.Surjective p := by
    intro i
    obtain ⟨y, hy⟩ := a.onto i
    exact ⟨y.1, (eq y).symm.trans hy⟩
  have b (i : Fin k) : i ≤ p i := by
    have t : (univ.filter fun y : Blocks k => y.1 = i) ⊆
        univ.filter fun y => g y = p i := by
      apply monotone_filter_right
      intro y _ hy
      rw [eq, hy]
    have c := card_le_card t
    rw [blockCard canonGood canonRank, blockCard h a] at c
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp c
  let rec same (i : Fin k) : p i = i := by
    obtain ⟨j, hj⟩ := sur i
    have ji := b j
    rw [hj] at ji
    rcases ji.eq_or_lt with e | e
    · exact e ▸ hj
    · have q := same j
      exact False.elim (e.ne (q.symm.trans hj))
  termination_by i.val
  exact (eq x).trans (same _)

private lemma move {r : Tri (Blocks k)} (h : Good r) (hr : Fixed r)
    (a : Ranking r k Sigma.fst) (x y z : Blocks k) (d : ℕ) (b : r x y z) :
    r x (shift d y) (shift d z) :=
  h.2.2.2.1 (shift d x) x _ _ ((a.le _ _).mpr le_rfl) ((a.le _ _).mpr le_rfl)
    ((hr d x y z).mpr b)

-- A shift preserving a class permutes its two children. Its square therefore
-- preserves each child. Starting at the root gives the shift at every depth.
private lemma doubleStep {r : Tri (Blocks k)} (h : Good r) (hr : Fixed r)
    (a : Ranking r k Sigma.fst) (x y : Blocks k) (b : x.1 ≤ y.1) :
    r x y (shift (2 ^ x.1.val) y) := by
  have t := h.2.2.2.2.1
  by_cases e : x.1.val = 0
  · exact h.2.2.2.2.2.1 x y _ (fun w => (a.le _ _).mpr (by omega))
      ((a.le _ _).mpr le_rfl) ((a.le _ _).mpr le_rfl)
  let i : Fin k := ⟨x.1.val - 1, by omega⟩
  let v := pt i 0
  have vi : v.1.val + 1 = x.1.val := Nat.sub_add_cancel (by omega)
  let d := 2 ^ v.1.val
  let z := shift d y
  let w := shift d z
  have yz : r v y z := doubleStep h hr a v y (by omega)
  have zw : r v z w := move h hr a v y z d yz
  have target : r x y w := by
    by_cases c : r x y z
    · exact (t x y z w c).mpr (move h hr a x y z d c)
    obtain ⟨u, _, _, hu⟩ := h.2.2.2.2.2.2.2 v x y
      ((nextRank a).mpr vi.symm) ((a.le _ _).mpr b)
    have uz := ((hu z).mp yz).resolve_left c
    have yw := (t v y z w yz).mpr zw
    apply ((hu w).mp yw).resolve_right
    intro uw
    have zt := (t x u z w uz).mp uw
    have back := (hr d x y z).mp (h.2.2.2.1 x (shift d x) z w
      ((a.le _ _).mpr le_rfl) ((a.le _ _).mpr le_rfl) zt)
    exact c back
  have ew : w = shift (2 ^ x.1.val) y := by
    change shift d (shift d y) = _
    rw [shiftAdd, ← Nat.mul_two, ← vi, pow_succ]
  exact ew ▸ target
termination_by x.1.val
decreasing_by
  change x.1.val - 1 < x.1.val
  omega

private lemma containsCanon {r : Tri (Blocks k)} (h : Good r) (hr : Fixed r)
    (a : Ranking r k Sigma.fst) (x y z : Blocks k) (c : canonical x y z) : r x y z := by
  let d := 2 ^ x.1.val
  have step (u : Blocks k) (b : x.1 ≤ u.1) (n : ℕ) : r x u (shift (d * n) u) := by
    induction n with
    | zero =>
      rw [Nat.mul_zero, shiftZero]
      exact (a.le _ _).mpr b
    | succ n ih =>
      rw [Nat.mul_succ, ← shiftAdd]
      exact (h.2.2.2.2.1 x u _ _ ih).mpr (doubleStep h hr a _ _ b)
  have base (u : Blocks k) (b : x.1 ≤ u.1) :
      r x (pt u.1 (u.2.val % d)) u := by
    have s := step (pt u.1 (u.2.val % d)) b (u.2.val / d)
    rwa [shiftPt, Nat.mod_add_div, reprPt] at s
  have e : pt y.1 (y.2.val % d) = pt z.1 (z.2.val % d) :=
    congrArg₂ pt c.1 c.2.2
  have s := base y c.2.1
  rw [e] at s
  exact (h.2.2.2.2.1 x _ y z s).mp (base z (c.2.1.trans c.1.le))

private lemma uniqueFixed {r : Tri (Blocks k)} (h : Good r) (hr : Fixed r) :
    r = canonical := by
  classical
  obtain ⟨l, g, a⟩ := ranked h
  have kl : k = l := Nat.pow_right_injective (by decide : 2 ≤ 2)
    ((size canonGood (canonRank (k := k))).symm.trans (size h a))
  subst l
  have e : g = Sigma.fst := funext (actualRank h hr a)
  subst g
  funext x y z
  apply propext
  refine ⟨fun b => ?_, containsCanon h hr a x y z⟩
  have le := (limits h a b).2
  have sub : univ.filter (canonical x y) ⊆ univ.filter (r x y) :=
    monotone_filter_right _ (fun u _ => containsCanon h hr a x y u)
  have eq := eq_of_subset_of_card_le sub (by
    rw [rowCard canonGood canonRank _ _ le, rowCard h a _ _ le])
  exact (mem_filter.mp (eq.symm ▸ (show z ∈ univ.filter (r x y) from
    mem_filter.mpr ⟨mem_univ _, b⟩) : z ∈ univ.filter (canonical x y))).2

private def rotate (d : ℕ) (r : Tri (Blocks k)) : Tri (Blocks k) :=
  fun x y z => r (shift d x) (shift d y) (shift d z)

private lemma rotateAdd (m n : ℕ) (r : Tri (Blocks k)) :
    rotate m (rotate n r) = rotate (m + n) r := by
  funext x y z
  simp only [rotate, shiftAdd]

private lemma rotateGood (d : ℕ) (r : Tri (Blocks k)) (h : Good r) :
    Good (rotate d r) := by
  have inj : Function.Injective (shift (k := k) d) := by
    intro x y e
    have t := congrArg (fun u : Blocks k => u.1) e
    change x.1 = y.1 at t
    have a := congrArg (fun u : Blocks k => u.2.val) e
    change (x.2.val + d) % 2 ^ x.1.val = (y.2.val + d) % 2 ^ y.1.val at a
    have b : 2 ^ x.1.val = (2 ^ y.1.val : ℕ) := congrArg (fun i : Fin k => 2 ^ i.val) t
    have a' := (congrArg (fun m => (x.2.val + d) % m) b.symm).trans a
    have c := (ptEq y.1 x.2.val y.2.val).mpr (Nat.ModEq.add_right_cancel' d a')
    exact (reprPt x).symm.trans ((congrArg (fun i => pt i x.2.val) t).trans
      (c.trans (reprPt y)))
  exact (pull (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)) r).mpr h

open scoped Classical in
private lemma parity [DecidableEq X] (s : Finset X) (g : X → X) (hg : ∀ x ∈ s, g x ∈ s)
    (hi : ∀ x ∈ s, g (g x) = x) :
    s.card ≡ (s.filter fun x => g x = x).card [MOD 2] := by
  let t := s.filter fun x => ¬g x = x
  have h : (∑ _ ∈ t, (1 : ZMod 2)) = 0 := by
    apply sum_involution (fun x _ => g x)
    · exact fun _ _ => by decide
    · exact fun _ hx _ => (mem_filter.mp hx).2
    · intro x hx
      obtain ⟨a, b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hg x a, fun e => b (e.symm.trans (hi x a))⟩
    · exact fun x hx => hi x (mem_filter.mp hx).1
  have zero : (t.card : ZMod 2) = 0 := by simpa using h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have eq : (s.filter fun x => g x = x).card + t.card = s.card :=
    card_filter_add_card_filter_not _
  rw [← eq, Nat.cast_add, zero, add_zero]

open scoped Classical in
-- On models fixed by a shift of 2^(n+1), the shift of 2^n acts by an involution.
-- Removing pairs leaves just the models fixed by that smaller shift.
private lemma oddModels (k : ℕ) :
    (univ.filter (Good (X := Blocks k))).card ≡ 1 [MOD 2] := by
  let s := fun n : ℕ => univ.filter fun r : Tri (Blocks k) =>
    Good r ∧ rotate (2 ^ n) r = r
  have mem (n : ℕ) (r : Tri (Blocks k)) :
      r ∈ s n ↔ Good r ∧ rotate (2 ^ n) r = r := by simp [s]
  have base : s 0 = {canonical} := by
    ext r
    rw [mem, pow_zero, mem_singleton]
    constructor
    · rintro ⟨h, b⟩
      apply uniqueFixed h
      intro d x y z
      have eq : rotate d r = r := by
        induction d with
        | zero => funext u v w; simp only [rotate, shiftZero]
        | succ d ih => rw [← rotateAdd, b, ih]
      exact iff_of_eq (congrFun (congrFun (congrFun eq x) y) z)
    · rintro rfl
      exact ⟨canonGood, by funext x y z; exact propext (canonShift _ _ _ _)⟩
  have ind (n : ℕ) : (s n).card ≡ 1 [MOD 2] := by
    induction n with
    | zero => rw [base, card_singleton]
    | succ n ih =>
      let g := rotate (k := k) (2 ^ n)
      have twice (r : Tri (Blocks k)) : g (g r) = rotate (2 ^ (n + 1)) r := by
        rw [pow_succ, Nat.mul_two, ← rotateAdd]
      have inv (r) (hr : r ∈ s (n + 1)) : g (g r) = r :=
        (twice r).trans ((mem _ _).mp hr).2
      have sub (r) (hr : r ∈ s (n + 1)) : g r ∈ s (n + 1) :=
        (mem _ _).mpr ⟨rotateGood _ _ ((mem _ _).mp hr).1, by rw [← twice, inv r hr]⟩
      have eq : ((s (n + 1)).filter fun r => g r = r) = s n := by
        ext r
        rw [mem_filter, mem, mem, ← twice]
        exact ⟨fun b => ⟨b.1.1, b.2⟩, fun ⟨h, b⟩ =>
          ⟨⟨h, by change g r = r at b; rw [b, b]⟩, b⟩⟩
      exact (parity _ g sub inv).trans (by rw [eq]; exact ih)
  have top : s k = univ.filter Good := by
    ext r
    rw [mem]
    have e : rotate (2 ^ k) r = r := by funext x y z; simp only [rotate, shiftPow]
    simp [e]
  rw [← top]
  exact ind k

open scoped Classical in
private lemma countEquiv [Fintype X] [DecidableEq X] {n : ℕ} (e : X ≃ Fin n) :
    specCount sentence n = (univ.filter (Good (X := X))).card := by
  let s := univ.filter (Good (X := X))
  let pack := fun r : Tri X =>
    {p : Fin n × Fin n × Fin n | r (e.symm p.1) (e.symm p.2.1) (e.symm p.2.2)}
  let E : {A : Set (Fin n × Fin n × Fin n) //
      @Sentence.Realize ternaryLanguage (Fin n) (ternaryStructure A) sentence} ≃ ↥s :=
    { toFun := fun A => ⟨fun x y z => unpack A.val (e x) (e y) (e z),
        mem_filter.mpr ⟨mem_univ _, (pull e _).mpr ((semantics _).mp A.property)⟩⟩
      invFun := fun r => ⟨pack r.val, (semantics _).mpr
        ((pull e.symm _).mpr (mem_filter.mp r.property).2)⟩
      left_inv := by
        intro A
        apply Subtype.ext
        ext ⟨x, y, z⟩
        simp [pack, unpack]
      right_inv := by
        intro r
        apply Subtype.ext
        funext x y z
        simp [pack, unpack] }
  exact (Nat.card_congr E).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

private lemma oddCount (k : ℕ) : specCount sentence (2 ^ k - 1) % 2 = 1 := by
  have c : Fintype.card (Blocks k) = 2 ^ k - 1 := by
    have := size canonGood (canonRank (k := k))
    omega
  rw [countEquiv (Fintype.equivFinOfCardEq c)]
  have h := oddModels k
  unfold Nat.ModEq at h
  exact h

private lemma support (n : ℕ) (h : specCount sentence n ≠ 0) : ∃ k : ℕ, n + 1 = 2 ^ k := by
  classical
  rw [countEquiv (Equiv.refl (Fin n))] at h
  obtain ⟨r, hr⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have good := (mem_filter.mp hr).2
  obtain ⟨k, f, a⟩ := ranked good
  exact ⟨k, by simpa using size good a⟩

end Helpers

/--
Resolved false: Fischer and Makowsky constructed a first-order sentence `φ` with a single ternary
relation symbol whose counting function `f_φ(n)` is not ultimately periodic modulo some `m`, so the
Specker-Blatter theorem fails for ternary relations, already for first-order definable classes.
Source: Open Problem Garden, Blatter-Specker Theorem for ternary relations (node 37444; J. A.
Makowsky), http://www.openproblemgarden.org/op/blatter_specker_theorem_for_ternary_relations;
resolution: E. Fischer and J. A. Makowsky, Extensions and limits of the Specker-Blatter theorem, J.
Symb. Log. 89 (2024), 1284-1312, doi:10.1017/jsl.2024.17; arXiv:2206.12135, Theorem 6.3 (Ternary
Counter-Example): there is an FOL-sentence φ with only one ternary relation symbol such that Sp_φ(n)
is not an MC-sequence (MC-finite: satisfies a linear recurrence modulo m for each m); Section 12,
Theorem 12.10: such a sentence whose counting function is not ultimately periodic modulo 2;
abstract: 'The Specker-Blatter Theorem does not hold already for C with one ternary relation
definable in First Order Logic FOL. This was left open since 1983',
https://doi.org/10.1017/jsl.2024.17.
-/
public theorem speckerBlatterTernary_refuted : ¬ speckerBlatterTernary
    := by
  intro h
  obtain ⟨p, hp, N, hN⟩ := h sentence 2 (by decide)
  let k := N + p + 1
  have big : N + p < 2 ^ k := lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
  have per := hN (2 ^ k - 1) (by omega)
  rw [oddCount] at per
  obtain ⟨j, hj⟩ := support (2 ^ k - 1 + p) (by omega)
  rcases le_or_gt j k with a | a
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) a
    omega
  · have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j from a)
    rw [pow_succ] at t
    omega

end MathlibExt.ModelTheory.SpeckerBlatterTernaryOpenGardenProblem37444Wanted
