/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.LinearStacks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.Complex.Wiman
import MathlibExt.Data.Nat.Choose.CentralBinomWallisBounds
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational

/-!
# Generating functions of linear stacks

The diagram counts satisfy a cubic for zigzag stacks and a quintic for each regularity parameter
`m ≥ 2`; their coefficients have square-root asymptotics.

## References

* [W. Y. C. Chen, Q.-H. Guo, L. H. Sun and J. Wang, *Zigzag stacks and m-regular linear stacks*
  (arXiv:1406.0947v1, §§2–6, Theorems 1.5, 2.1, 2.2 and 3.1)][chen2014zigzag].
* [R. Müller and M. E. Nebel, *Combinatorics of RNA Secondary Structures with Base Triples*
  (pp. 619–648)][muller2015baseTriples] (not read; unverified).
-/

namespace WantedExt.Combinatorics.Enumerative.LinearStacksWanted

-- Common operations on arc diagrams: restricting to an interval, translating, reflecting, and
-- counting by the outermost arc.
namespace ArcCuts

open ArcDiagram Finset

private abbrev Diagram :=
  Finset (ℕ × ℕ)

private def OpensTo (D : Diagram) (j : ℕ) : Prop :=
  (1, j) ∈ D ∧ ∀ b ∈ D, b.1 = 1 → b.2 ≤ j

private def degree (f : ℕ × ℕ → ℕ) (v : ℕ) (D : Diagram) : ℕ :=
  (D.filter fun a => f a = v).card

private theorem union_degree {A B : Diagram} {j v : ℕ} (f : ℕ × ℕ → ℕ)
    (ha : ∀ a ∈ A, f a ≤ j) (hb : ∀ b ∈ B, j < f b) :
    degree f v (A ∪ B) = if v ≤ j then degree f v A else degree f v B := by
  unfold degree
  rw [filter_union]
  by_cases hv : v ≤ j
  · have he : B.filter (fun a => f a = v) = ∅ :=
      filter_eq_empty_iff.mpr fun a hm he => (not_lt_of_ge hv) (he ▸ hb a hm)
    simp [he, hv]
  · have he : A.filter (fun a => f a = v) = ∅ :=
      filter_eq_empty_iff.mpr fun a hm he => hv (he ▸ ha a hm)
    simp [he, hv]

private theorem degree_insert {A : Diagram} {a : ℕ × ℕ} (ha : a ∉ A) (f : ℕ × ℕ → ℕ)
    (v : ℕ) : degree f v (insert a A) = degree f v A + if f a = v then 1 else 0 := by
  by_cases hf : f a = v <;> simp [degree, filter_insert, hf, ha]

private def middle (j : ℕ) (D : Diagram) :=
  (D.filter (fun a => a.2 ≤ j)).erase (1, j)

private def glue (j : ℕ) (A B : Diagram) : Diagram :=
  insert (1, j) A ∪ B

private def translateArc (k : ℕ) (a : ℕ × ℕ) :=
  (k + a.1, k + a.2)

private def translate (k : ℕ) (D : Diagram) :=
  D.image (translateArc k)

private def untranslate (k : ℕ) (D : Diagram) :=
  D.image fun a => (a.1 - k, a.2 - k)

private theorem translate_inj (k : ℕ) : Function.Injective (translateArc k) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa [translateArc] using h

private theorem shift_degrees (D : Diagram) (k v : ℕ) :
    ldeg (translate k D) (k + v) = ldeg D v ∧ rdeg (translate k D) (k + v) = rdeg D v := by
  constructor <;>
    simp [ldeg, rdeg, translate, filter_image, card_image_of_injective _ (translate_inj k),
      translateArc]

private theorem untranslate_translate (k : ℕ) (D : Diagram) :
    untranslate k (translate k D) = D := by
  ext ⟨a, b⟩
  simp [translate, untranslate, translateArc]

private def reflectArc (n : ℕ) (a : ℕ × ℕ) :=
  (n + 1 - a.2, n + 1 - a.1)

private def reflect (n : ℕ) (D : Diagram) :=
  D.image (reflectArc n)

private theorem reflect_arc_twice {n : ℕ} {a : ℕ × ℕ} (ha : a.1 ≤ n) (hb : a.2 ≤ n) :
    reflectArc n (reflectArc n a) = a := by
  apply Prod.ext <;> simp only [reflectArc] <;> omega

private theorem reflect_twice {n : ℕ} {D : Diagram} (h : IsStack n D) :
    reflect n (reflect n D) = D := by
  have inv (a : ℕ × ℕ) (ha : a ∈ D) : reflectArc n (reflectArc n a) = a := by
    have := h.1 _ ha
    apply reflect_arc_twice <;> omega
  ext z
  constructor
  · intro hz
    obtain ⟨b, hb, he⟩ := mem_image.mp hz
    obtain ⟨a, ha, hw⟩ := mem_image.mp hb
    rw [← he, ← hw, inv a ha]
    exact ha
  · intro hz
    exact mem_image.mpr ⟨_, mem_image_of_mem _ hz, inv z hz⟩

private theorem reflect_degrees {n : ℕ} {D : Diagram} (h : IsStack n D) (v : ℕ)
    (hv : v ≤ n) :
    ldeg (reflect n D) (n + 1 - v) = rdeg D v ∧ rdeg (reflect n D) (n + 1 - v) = ldeg D v := by
  have inj : Set.InjOn (reflectArc n) D := by
    intro a ha b hb he
    have ca := h.1 a ha
    have cb := h.1 b hb
    apply Prod.ext <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he <;>
        simp only [reflectArc] at h1 h2 <;>
      omega
  have eqv (u : ℕ) (hu : u ≤ n) : n + 1 - u = n + 1 - v ↔ u = v := by omega
  constructor
  · unfold ldeg rdeg reflect
    rw [filter_image, card_image_of_injOn (inj.mono (mod_cast filter_subset ..))]
    congr 1
    apply filter_congr
    intro a ha
    have := h.1 _ ha
    exact eqv a.1 (by omega)
  · unfold rdeg ldeg reflect
    rw [filter_image, card_image_of_injOn (inj.mono (mod_cast filter_subset ..))]
    congr 1
    apply filter_congr
    intro a ha
    exact eqv a.2 (h.1 _ ha).2.2

private def Quiet (D : Diagram) :=
  ∀ a ∈ D, 1 < a.1

private theorem quiet_iff {D : Diagram} {n : ℕ} (h : IsStack n D) :
    Quiet D ↔ rdeg D 1 = 0 := by
  simp only [rdeg, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro H a ha
    exact (H a ha).ne'
  · intro H a ha
    have hh := H ha
    have := h.1 _ ha
    omega

private def tag {k : ℕ} (D : Diagram) : Option (Fin k) → Prop
  | none => Quiet D
  | some i => OpensTo D (i.val + 2)

private theorem unique_tag {k n : ℕ} {D : Diagram} (h : IsStack n D)
    (cap : ∀ a ∈ D, a.1 = 1 → a.2 ≤ k + 1) : ∃! t : Option (Fin k), tag D t := by
  classical
  by_cases hq : Quiet D
  · refine ⟨none, hq, ?_⟩
    intro t ht
    cases t with
    | none => rfl
    | some i => exact False.elim ((lt_irrefl 1) (hq _ ht.1))
  · have hex : ∃ a ∈ D, a.1 = 1 := by
      by_contra! hh
      exact hq (fun a ha => by have := hh a ha; have := h.1 a ha; omega)
    let ends := (D.filter fun a => a.1 = 1).image Prod.snd
    obtain ⟨a, ha, hh⟩ := hex
    have hne : ends.Nonempty := ⟨a.2, mem_image_of_mem _ (mem_filter.mpr ⟨ha, hh⟩)⟩
    let j := ends.max' hne
    obtain ⟨z, hz, eq⟩ := mem_image.mp (ends.max'_mem hne)
    obtain ⟨hzD, hz₁⟩ := mem_filter.mp hz
    have hez : z = (1, j) := Prod.ext hz₁ eq
    have hjD : (1, j) ∈ D := hez ▸ hzD
    have hjb := cap (1, j) hjD rfl
    have hj₂ := (h.1 (1, j) hjD).2.1
    let i : Fin k := ⟨j - 2, by simp only at hjb hj₂; omega⟩
    have hii : i.val + 2 = j := by dsimp [i]; omega
    have ho : OpensTo D j :=
      ⟨hjD, fun b hb he => ends.le_max' _ (mem_image_of_mem _ (mem_filter.mpr ⟨hb, he⟩))⟩
    refine ⟨some i, (by change OpensTo D (i.val + 2); rwa [hii]), ?_⟩
    intro t ht
    cases t with
    | none => exact False.elim (hq ht)
    | some b =>
      change OpensTo D (b.val + 2) at ht
      have h₁ := ht.2 _ ho.1 rfl
      have h₂ := ho.2 _ ht.1 rfl
      congr 1
      apply Fin.ext
      change j ≤ b.val + 2 at h₁
      change b.val + 2 ≤ j at h₂
      omega

private theorem mem_diagrams {D : Diagram} {n : ℕ} (hs : IsStack n D) : D ∈ diagrams n := by
  apply mem_powerset.mpr
  intro a ha
  have h := hs.1 a ha
  exact
    mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        h.2.1⟩

private theorem finite_diagrams {P : Diagram → Prop} {n : ℕ} (hp : ∀ D, P D → IsStack n D) :
    Finite (Subtype P) :=
  Finite.of_injective
    (fun D : Subtype P => (⟨D.val, mem_diagrams (hp D D.2)⟩ : ↥(diagrams n)))
    (fun _ _ he => Subtype.ext (congrArg (fun z : ↥(diagrams n) => z.val) he))

private noncomputable def tagEquiv {P : Diagram → Prop} {k : ℕ}
    (h : ∀ D, P D → ∃! t : Option (Fin k), tag D t) :
    Subtype P ≃ Σ t : Option (Fin k), { D : Diagram // P D ∧ tag D t }
    where
  toFun D := ⟨(h D D.2).exists.choose, ⟨D, D.2, (h D D.2).exists.choose_spec⟩⟩
  invFun w := ⟨w.2, w.2.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨t, D, hD, ht⟩
    have he := (h D hD).unique (h D hD).exists.choose_spec ht
    cases he
    rfl

private theorem tag_count {N k : ℕ} {P : Diagram → Prop} (hz : ∀ D, P D → IsStack N D)
    (cap : ∀ D, P D → ∀ a ∈ D, a.1 = 1 → a.2 ≤ k + 1) :
    Nat.card (Subtype P) =
      Nat.card { D // P D ∧ Quiet D } +
        ∑ i : Fin k, Nat.card { D // P D ∧ OpensTo D (i.val + 2) } := by
  classical
  let finFib (i : Option (Fin k)) : Finite { D // P D ∧ tag D i } :=
    finite_diagrams (fun D h => hz D h.1)
  rw [Nat.card_congr (tagEquiv (fun D h => unique_tag (hz _ h) (cap _ h))), Nat.card_sigma,
    Fintype.sum_option]
  rfl

end ArcCuts

-- In a zigzag stack no vertex both closes and opens an arc, so cutting at the longest arc from
-- vertex one leaves two disjoint pieces.
namespace Zigzag

open ArcCuts ArcDiagram Finset

private theorem no_shared_end_start {D : Diagram} {n : ℕ} (h : IsZigzagStack n D)
    {a b : ℕ × ℕ} (ha : a ∈ D) (hb : b ∈ D) : a.2 ≠ b.1 := by
  intro he
  have h₁ := h.1.1 a ha
  have hv := h.2 a.2 (mem_Icc.mpr ⟨by omega, h₁.2.2⟩)
  have hl : 0 < ldeg D a.2 := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hr : 0 < rdeg D a.2 := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, he.symm⟩⟩
  omega

private theorem zigzag_cut {n j : ℕ} {D : Diagram} (h : IsZigzagStack n D)
    (hj : OpensTo D j) {e : ℕ × ℕ} (he : e ∈ D) : e.2 ≤ j ∨ j < e.1 := by
  have he₁ := h.1.1 e he
  have hnc := h.1.2 (1, j) hj.1 e he
  have hne := no_shared_end_start h hj.1 he
  have hm := hj.2 e he
  simp only at hnc hne
  by_cases hh : e.1 = 1
  · exact Or.inl (hm hh)
  · omega

private theorem zig_degrees {n : ℕ} {D : Diagram} (h : IsZigzagStack n D) (v : ℕ) :
    ldeg D v ≤ 2 ∧ rdeg D v ≤ 2 := by
  constructor
  · by_contra! hc
    obtain ⟨a, ha⟩ :=
      card_pos.mp
        (show 0 < (D.filter (fun a => a.2 = v)).card by change 0 < ldeg D v; omega)
    have hv := (mem_filter.mp ha).2
    have hA := h.1.1 a (mem_filter.mp ha).1
    subst v
    have := (h.2 a.2 (mem_Icc.mpr ⟨by omega, by omega⟩)).1
    omega
  · by_contra! hc
    obtain ⟨a, ha⟩ :=
      card_pos.mp
        (show 0 < (D.filter (fun a => a.1 = v)).card by change 0 < rdeg D v; omega)
    have hv := (mem_filter.mp ha).2
    have hA := h.1.1 a (mem_filter.mp ha).1
    subst v
    have := (h.2 a.1 (mem_Icc.mpr ⟨by omega, by omega⟩)).1
    omega

private theorem zig_mk {n : ℕ} {D : Diagram} (hs : IsStack n D)
    (hd : ∀ v, ldeg D v ≤ 2 ∧ rdeg D v ≤ 2) (hn : ∀ a ∈ D, ∀ b ∈ D, a.2 ≠ b.1) :
    IsZigzagStack n D := by
  refine ⟨hs, fun v _ => ?_⟩
  have hdeg := hd v
  by_cases hleft : 0 < ldeg D v
  · by_cases hright : 0 < rdeg D v
    · obtain ⟨a, ha⟩ := card_pos.mp hleft
      obtain ⟨b, hb⟩ := card_pos.mp hright
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      obtain ⟨hb, hf⟩ := mem_filter.mp hb
      exact False.elim (hn a ha b hb (he.trans hf.symm))
    · omega
  · omega

private theorem sub_zig {n k : ℕ} {D E : Diagram} (h : IsZigzagStack n D) (hs : E ⊆ D)
    (hb : ∀ a ∈ E, a.2 ≤ k) : IsZigzagStack k E := by
  apply zig_mk
  · exact
      ⟨fun a ha => ⟨(h.1.1 a (hs ha)).1, (h.1.1 a (hs ha)).2.1, hb a ha⟩, fun a ha b hba =>
        h.1.2 a (hs ha) b (hs hba)⟩
  · intro v
    exact
      ⟨(card_le_card (filter_subset_filter _ hs)).trans (zig_degrees h v).1,
        (card_le_card (filter_subset_filter _ hs)).trans (zig_degrees h v).2⟩
  · exact fun _ ha _ hb => no_shared_end_start h (hs ha) (hs hb)

private theorem append_zig {j n : ℕ} {A B : Diagram} (hjn : j ≤ n) (hA : IsZigzagStack j A)
    (hB : IsZigzagStack n B) (hb : ∀ z ∈ B, j < z.1) : IsZigzagStack n (A ∪ B) := by
  have sep {a b : ℕ × ℕ} (ha : a ∈ A) (h : b ∈ B) : a.2 < b.1 :=
    (hA.1.1 _ ha).2.2.trans_lt (hb _ h)
  apply zig_mk
  · constructor
    · intro a ha
      rcases mem_union.mp ha with h | h
      · obtain ⟨u, v, w⟩ := hA.1.1 _ h
        exact ⟨u, v, w.trans hjn⟩
      · exact hB.1.1 _ h
    · intro a ha b hm
      rcases mem_union.mp ha with h₁ | h₁ <;> rcases mem_union.mp hm with h₂ | h₂
      · exact hA.1.2 _ h₁ _ h₂
      · have := sep h₁ h₂
        omega
      · have := sep h₂ h₁
        have := (hA.1.1 _ h₂).2.1
        omega
      · exact hB.1.2 _ h₁ _ h₂
  · intro v
    change degree Prod.snd v (A ∪ B) ≤ 2 ∧ degree Prod.fst v (A ∪ B) ≤ 2
    rw [union_degree Prod.snd (fun a ha => (hA.1.1 _ ha).2.2)
        (fun b h => (hb _ h).trans (hB.1.1 _ h).2.1),
      union_degree Prod.fst (fun a ha => (hA.1.1 _ ha).2.1.le.trans (hA.1.1 _ ha).2.2) hb]
    split <;>
      first
      | exact zig_degrees hA v
      | exact zig_degrees hB v
  · intro a ha b hm
    rcases mem_union.mp ha with h₁ | h₁ <;> rcases mem_union.mp hm with h₂ | h₂
    · exact no_shared_end_start hA h₁ h₂
    · exact (sep h₁ h₂).ne
    · have := sep h₂ h₁
      have := (hA.1.1 _ h₂).2.1
      have := (hB.1.1 _ h₁).2.1
      omega
    · exact no_shared_end_start hB h₁ h₂

private def Inner (j : ℕ) (A : Diagram) : Prop :=
  IsZigzagStack j A ∧ (1, j) ∉ A ∧ rdeg A 1 ≤ 1 ∧ ldeg A j ≤ 1

private def After (j n : ℕ) (B : Diagram) : Prop :=
  IsZigzagStack n B ∧ ∀ b ∈ B, j < b.1

private theorem enclose_zig {j : ℕ} (hj : 1 < j) {A : Diagram} (h : Inner j A) :
    IsZigzagStack j (insert (1, j) A) := by
  obtain ⟨hA, he, hR, hL⟩ := h
  apply zig_mk
  · constructor
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨le_rfl, hj, le_rfl⟩
      · exact hA.1.1 _ ha
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · simp
      · have := hA.1.1 _ hb
        simp only
        omega
      · have := hA.1.1 _ ha
        simp only
        omega
      · exact hA.1.2 _ ha _ hb
  · intro v
    change degree Prod.snd v _ ≤ 2 ∧ degree Prod.fst v _ ≤ 2
    rw [degree_insert he, degree_insert he]
    change ldeg A v + (if j = v then 1 else 0) ≤ 2 ∧ rdeg A v + (if 1 = v then 1 else 0) ≤ 2
    have hv := zig_degrees hA v
    split_ifs <;> subst_vars <;> omega
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact hj.ne'
    · have := hA.1.1 _ hb
      simp only
      omega
    · have := hA.1.1 _ ha
      simp only
      omega
    · exact no_shared_end_start hA ha hb

private def suffix (j : ℕ) (D : Diagram) :=
  D.filter (fun a => j < a.1)

private theorem middle_ok {n j : ℕ} {D : Diagram} (h : IsZigzagStack n D)
    (hj : OpensTo D j) : Inner j (middle j D) := by
  have hI : middle j D ⊆ D := (erase_subset ..).trans (filter_subset ..)
  have hS : insert (1, j) (middle j D) ⊆ D := insert_subset_iff.mpr ⟨hj.1, hI⟩
  have hn : (1, j) ∉ middle j D := by simp [middle]
  have hdeg (f : ℕ × ℕ → ℕ) (v : ℕ) :
    degree f v (middle j D) + (if f (1, j) = v then 1 else 0) ≤ degree f v D := by
    rw [← degree_insert hn]
    exact card_le_card (filter_subset_filter _ hS)
  refine ⟨sub_zig h hI (fun _ ha => (mem_filter.mp (mem_of_mem_erase ha)).2), hn, ?_, ?_⟩
  · have h1 : rdeg (middle j D) 1 + 1 ≤ rdeg D 1 := by
      simpa [degree, rdeg] using hdeg Prod.fst 1
    have := (zig_degrees h 1).2
    omega
  · have h1 : ldeg (middle j D) j + 1 ≤ ldeg D j := by
      simpa [degree, ldeg] using hdeg Prod.snd j
    have := (zig_degrees h j).1
    omega

private theorem suffix_ok {n : ℕ} {D : Diagram} (h : IsZigzagStack n D) (j : ℕ) :
    After j n (suffix j D) :=
  ⟨sub_zig h (filter_subset ..) (fun _ ha => (h.1.1 _ (mem_filter.mp ha).1).2.2),
    fun _ ha => (mem_filter.mp ha).2⟩

private theorem open_glue {j n : ℕ} (hj : 1 < j) {A B : Diagram} (ha : Inner j A)
    (hb : After j n B) : OpensTo (glue j A B) j := by
  refine ⟨mem_union_left _ (mem_insert_self ..), ?_⟩
  intro z hz he
  rcases mem_union.mp hz with h | h
  · rcases mem_insert.mp h with rfl | hh
    · exact le_rfl
    · exact (ha.1.1.1 _ hh).2.2
  · have := hb.2 _ h
    omega

private theorem glue_split {n j : ℕ} {D : Diagram} (h : IsZigzagStack n D)
    (hj : OpensTo D j) : glue j (middle j D) (suffix j D) = D := by
  ext a
  simp only [glue, middle, suffix, mem_union, mem_insert, mem_erase, mem_filter]
  constructor
  · rintro ((rfl | ⟨_, ha, _⟩) | ⟨ha, _⟩)
    · exact hj.1
    all_goals exact ha
  · intro ha
    by_cases he : a = (1, j)
    · exact Or.inl (Or.inl he)
    · rcases zigzag_cut h hj ha with hi | ho
      · exact Or.inl (Or.inr ⟨he, ha, hi⟩)
      · exact Or.inr ⟨ha, ho⟩

private theorem split_glue {n j : ℕ} (hj : 1 < j) {A B : Diagram} (ha : Inner j A)
    (hb : After j n B) : middle j (glue j A B) = A ∧ suffix j (glue j A B) = B := by
  constructor
  · ext z
    simp only [middle, glue, mem_erase, mem_filter, mem_union, mem_insert]
    constructor
    · rintro ⟨hne, (h | h) | h, hle⟩
      · exact False.elim (hne h)
      · exact h
      · have := hb.2 _ h
        have := (hb.1.1.1 _ h).2.1
        omega
    · intro hz
      exact ⟨fun he => ha.2.1 (he ▸ hz), Or.inl (Or.inr hz), (ha.1.1.1 _ hz).2.2⟩
  · ext z
    simp only [suffix, glue, mem_filter, mem_union, mem_insert]
    constructor
    · rintro ⟨(rfl | h) | h, hlt⟩
      · simp only at hlt
        omega
      · have := ha.1.1.1 _ h
        omega
      · exact h
    · intro hz
      exact ⟨Or.inr hz, hb.2 _ hz⟩

private theorem translate_untranslate {k n : ℕ} {D : Diagram} (hd : After k n D) :
    translate k (untranslate k D) = D := by
  have eqv (a : ℕ × ℕ) (ha : a ∈ D) : translateArc k (a.1 - k, a.2 - k) = a := by
    have := hd.2 _ ha
    have := hd.1.1.1 _ ha
    apply Prod.ext <;> simp only [translateArc] <;> omega
  ext a
  constructor
  · intro ha
    obtain ⟨_, hz, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    simpa [eqv b hb] using hb
  · intro ha
    exact mem_image.mpr ⟨_, mem_image_of_mem _ ha, eqv a ha⟩

private theorem after_translate (k n : ℕ) (D : Diagram) :
    After k (k + n) (translate k D) ↔ IsZigzagStack n D := by
  have mem (a : ℕ × ℕ) (h : a ∈ D) : translateArc k a ∈ translate k D :=
    mem_image_of_mem _ h
  constructor
  · intro h
    apply zig_mk
    · constructor
      · intro a ha
        have h₁ := h.1.1.1 _ (mem _ ha)
        have h₂ := h.2 _ (mem _ ha)
        simp only [translateArc] at h₁ h₂
        omega
      · intro a ha b hb
        simpa [translateArc] using h.1.1.2 _ (mem _ ha) _ (mem _ hb)
    · intro v
      obtain ⟨hl, hr⟩ := shift_degrees D k v
      simpa only [hl, hr] using zig_degrees h.1 (k + v)
    · intro a ha b hb
      simpa [translateArc] using no_shared_end_start h.1 (mem _ ha) (mem _ hb)
  · intro h
    constructor
    · apply zig_mk
      · constructor
        · intro a ha
          obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
          have := h.1.1 _ hz
          simp only [translateArc]
          omega
        · intro a ha b hb
          obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
          simpa [translateArc] using h.1.2 _ hz _ hw
      · intro v
        by_cases hv : k ≤ v
        · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hv
          obtain ⟨hl, hr⟩ := shift_degrees D k z
          simpa only [hl, hr] using zig_degrees h z
        · have hem (f : ℕ × ℕ → ℕ) (hf : ∀ a, k ≤ f (translateArc k a)) :
            ((translate k D).filter fun a => f a = v) = ∅ := by
            apply filter_eq_empty_iff.mpr
            rintro a ha he
            obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
            exact hv (he ▸ hf b)
          simp [ldeg, rdeg, hem Prod.snd (fun _ => Nat.le_add_right ..),
            hem Prod.fst (fun _ => Nat.le_add_right ..)]
      · intro a ha b hb
        obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
        simpa [translateArc] using no_shared_end_start h hz hw
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      have := h.1.1 _ hz
      simp only [translateArc]
      omega

private theorem reflect_zig {n : ℕ} {D : Diagram} (h : IsZigzagStack n D) :
    IsZigzagStack n (reflect n D) := by
  constructor
  · constructor
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      have := h.1.1 _ hb
      simp only [reflectArc]
      omega
    · intro a ha b hb
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
      have hb' := h.1.1 _ hw
      have ha' := h.1.1 _ hz
      have hnc := h.1.2 w hw z hz
      simp only [reflectArc]
      omega
  · intro v hv
    obtain ⟨hvL, hvR⟩ := mem_Icc.mp hv
    let w := n + 1 - v
    have hw : w ∈ Icc 1 n := mem_Icc.mpr ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩
    have eqv : n + 1 - w = v := by dsimp [w]; omega
    obtain ⟨hl, hr⟩ := reflect_degrees h.1 w (mem_Icc.mp hw).2
    rw [eqv] at hl hr
    rw [hl, hr]
    have := h.2 w hw
    omega

private def bounded (N : ℕ) (l r : Prop) (D : Diagram) :=
  IsZigzagStack N D ∧ (l → rdeg D 1 ≤ 1) ∧ (r → ldeg D N ≤ 1) ∧ (l ∧ r → (1, N) ∉ D)

private def rightBound (N : ℕ) (r : Prop) (D : Diagram) :=
  IsZigzagStack N D ∧ (r → ldeg D N ≤ 1)

private def rightAfter (j N : ℕ) (r : Prop) (D : Diagram) :=
  After j N D ∧ (r → ldeg D N ≤ 1)

private theorem right_after_count (j N : ℕ) (r : Prop) (hj : j ≤ N) :
    Nat.card (Subtype (rightAfter j N r)) = Nat.card (Subtype (rightBound (N - j) r)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  symm
  apply Nat.card_congr
  refine
    {
      toFun := fun D =>
        ⟨translate j D.1, (after_translate j n D.1).mpr D.2.1, fun hr => ?_⟩,
      invFun := fun E => ⟨untranslate j E.1, (after_translate j n _).mp ?_, fun hr => ?_⟩,
      left_inv := fun D => Subtype.ext (untranslate_translate j D.1),
      right_inv := fun E => Subtype.ext (translate_untranslate E.2.1) }
  · rw [(shift_degrees D.1 j n).1]
    exact D.2.2 hr
  · rw [translate_untranslate E.2.1]
    exact E.2.1
  · rw [← (shift_degrees (untranslate j E.1) j n).1, translate_untranslate E.2.1]
    exact E.2.2 hr

private theorem quiet_bounded (N : ℕ) (l r : Prop) (D : Diagram) :
    bounded N l r D ∧ Quiet D ↔ rightAfter 1 N r D := by
  constructor
  · rintro ⟨⟨h, _, hr, _⟩, hq⟩
    exact ⟨⟨h, hq⟩, hr⟩
  · rintro ⟨⟨h, hq⟩, hr⟩
    exact
      ⟨⟨h, fun _ => ((quiet_iff h.1).mp hq).trans_le (by decide), hr, fun _ he =>
          (lt_irrefl 1) (hq _ he)⟩,
        hq⟩

private theorem quiet_inner (j : ℕ) (D : Diagram) :
    Inner j D ∧ Quiet D ↔ rightAfter 1 j True D := by
  constructor
  · rintro ⟨⟨h, _, _, hl⟩, hq⟩
    exact ⟨⟨h, hq⟩, fun _ => hl⟩
  · rintro ⟨⟨h, hq⟩, hl⟩
    exact
      ⟨⟨h, fun he => (lt_irrefl 1) (hq _ he), ((quiet_iff h.1).mp hq).trans_le (by decide),
          hl trivial⟩,
        hq⟩

private theorem bounded_glue {n j : ℕ} (hj : 1 < j) (hjn : j ≤ n) (l r : Prop)
    (hgap : r → j < n) {A B : Diagram} (hA : Inner j A) (hB : After j n B) :
    bounded n l r (glue j A B) ↔ (l → Quiet A) ∧ (r → ldeg B n ≤ 1) := by
  let I := insert (1, j) A
  have hI := enclose_zig hj hA
  have hR : rdeg (glue j A B) 1 = rdeg A 1 + 1 := by
    change degree Prod.fst 1 (I ∪ B) = _
    rw [union_degree Prod.fst (fun z hz => (hI.1.1 _ hz).2.1.le.trans (hI.1.1 _ hz).2.2)
        hB.2,
      ite_eq_left hj.le, degree_insert hA.2.1]
    simp [degree, rdeg]
  have hL (hr : r) : ldeg (glue j A B) n = ldeg B n := by
    change degree Prod.snd n (I ∪ B) = _
    rw [union_degree Prod.snd (fun z hz => (hI.1.1 _ hz).2.2)
        (fun z hz => (hB.2 _ hz).trans (hB.1.1.1 _ hz).2.1),
      ite_eq_right (not_le.mpr (hgap hr))]
    rfl
  constructor
  · rintro ⟨_, h₁, h₂, _⟩
    refine ⟨fun hl => (quiet_iff hA.1.1).mpr ?_, fun hr => hL hr ▸ h₂ hr⟩
    have := h₁ hl
    omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨append_zig hjn hI hB.1 hB.2, fun hl => ?_, fun hr => hL hr ▸ h₂ hr, ?_⟩
    · rw [hR, (quiet_iff hA.1.1).mp (h₁ hl)]
    · rintro ⟨_, hr⟩ he
      have := (open_glue hj hA hB).2 _ he rfl
      exact (not_le.mpr (hgap hr)) this

private def boundedEquiv (N j : ℕ) (l r : Prop) (hj : 1 < j) (hjn : j ≤ N)
    (hg : r → j < N) :
    { D // bounded N l r D ∧ OpensTo D j } ≃
      { A // Inner j A ∧ (l → Quiet A) } × Subtype (rightAfter j N r)
    where
  toFun
    D := by
    have hA := middle_ok D.2.1.1 D.2.2
    have hB := suffix_ok D.2.1.1 j
    have h :=
      (bounded_glue hj hjn l r hg hA hB).mp
        (by
          rw [glue_split D.2.1.1 D.2.2]
          exact D.2.1)
    exact (⟨_, hA, h.1⟩, ⟨_, hB, h.2⟩)
  invFun
    p :=
    ⟨glue j p.1 p.2, (bounded_glue hj hjn l r hg p.1.2.1 p.2.2.1).mpr ⟨p.1.2.2, p.2.2.2⟩,
      open_glue hj p.1.2.1 p.2.2.1⟩
  left_inv D := Subtype.ext (glue_split D.2.1.1 D.2.2)
  right_inv
    p :=
    Prod.ext (Subtype.ext (split_glue hj p.1.2.1 p.2.2.1).1)
      (Subtype.ext (split_glue hj p.1.2.1 p.2.2.1).2)

private theorem bounded_count (N k : ℕ) (l r : Prop) (hN : k + 1 ≤ N)
    (cap : ∀ D, bounded N l r D → ∀ a ∈ D, a.1 = 1 → a.2 ≤ k + 1) (hgap : r → k + 1 < N) :
    Nat.card (Subtype (bounded N l r)) =
      Nat.card (Subtype (rightBound (N - 1) r)) +
        ∑ i : Fin k,
          Nat.card { A // Inner (i.val + 2) A ∧ (l → Quiet A) } *
            Nat.card (Subtype (rightBound (N - (i.val + 2)) r)) := by
  rw [tag_count (fun _ h => h.1.1) cap,
    Nat.card_congr (Equiv.subtypeEquivRight (quiet_bounded N l r)),
    right_after_count 1 N r (by omega)]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi : i.val + 2 ≤ k + 1 := by omega
  rw [Nat.card_congr
      (boundedEquiv N (i.val + 2) l r (by omega) (by omega)
        (fun hr => hi.trans_lt (hgap hr))),
    Nat.card_prod, right_after_count _ N r (by omega)]

private noncomputable def zcount (n : ℕ) :=
  Nat.card { D // IsZigzagStack n D }
private noncomputable def ecount (n : ℕ) :=
  Nat.card (Subtype (rightBound (n + 1) True))
private noncomputable def ccount (n : ℕ) :=
  Nat.card (Subtype (Inner (n + 2)))

private theorem zcount_eq (n : ℕ) : zcount n = zigzagStackCount n := by
  classical
  let s := (diagrams n).filter (IsZigzagStack n)
  have h : Nat.card { D // IsZigzagStack n D } = Nat.card (↥s) :=
    Nat.card_congr
      (Equiv.subtypeEquivRight fun D =>
        ⟨fun h => mem_filter.mpr ⟨mem_diagrams h.1, h⟩, fun h => (mem_filter.mp h).2⟩)
  exact h.trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe s))

private theorem left_count (n : ℕ) :
    Nat.card (Subtype (bounded (n + 1) True False)) = ecount n := by
  apply Nat.card_congr
  refine
    { toFun := fun D => ⟨reflect (n + 1) D, reflect_zig D.2.1, fun _ => ?_⟩,
      invFun := fun D =>
        ⟨reflect (n + 1) D, reflect_zig D.2.1, fun _ => ?_, False.elim, fun h => h.2.elim⟩,
      left_inv := fun D => Subtype.ext (reflect_twice D.2.1.1),
      right_inv := fun D => Subtype.ext (reflect_twice D.2.1.1) }
  · have he := (reflect_degrees D.2.1.1 1 (by omega)).1
    simpa using he.trans_le (D.2.2.1 trivial)
  · have he := (reflect_degrees D.2.1.1 (n + 1) le_rfl).2
    simpa using he.trans_le (D.2.2 trivial)

private theorem quiet_inner_count (i : ℕ) :
    Nat.card { D // Inner (i + 2) D ∧ (True → Quiet D) } = ecount i := by
  rw [Nat.card_congr
      (Equiv.subtypeEquivRight (q := rightAfter 1 (i + 2) True)
        (fun D => by simpa only [true_implies] using (quiet_inner (i + 2) D))),
    right_after_count 1 _ True (by omega)]
  rfl

private theorem right_false (n : ℕ) : Nat.card (Subtype (rightBound n False)) = zcount n := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun D => by simp [rightBound])

private theorem both_false (n : ℕ) :
    Nat.card (Subtype (bounded n False False)) = zcount n := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun D => by simp [bounded])

private theorem zig_rec (n : ℕ) :
    zcount (n + 1) = zcount n + ∑ i : Fin n, ccount i.val * zcount (n - 1 - i.val) := by
  have e :=
    bounded_count (n + 1) n False False le_rfl (fun _ h a ha _ => (h.1.1.1 a ha).2.2)
      False.elim
  have hs (i : Fin n) : n + 1 - (i.val + 2) = n - 1 - i.val := by omega
  simpa [both_false, right_false, ccount, hs] using e

private theorem left_rec (n : ℕ) :
    ecount n = zcount n + ∑ i : Fin n, ecount i.val * zcount (n - 1 - i.val) := by
  have e :=
    bounded_count (n + 1) n True False le_rfl (fun _ h a ha _ => (h.1.1.1 a ha).2.2)
      False.elim
  rw [left_count] at e
  simp_rw [quiet_inner_count] at e
  have hs (i : Fin n) : n + 1 - (i.val + 2) = n - 1 - i.val := by omega
  simpa [right_false, hs] using e

private theorem both_rec (n : ℕ) :
    ccount n = ecount n + ∑ i : Fin n, ecount i.val * ecount (n - 1 - i.val) := by
  have e :=
    bounded_count (n + 2) n True True (by omega)
      (by
        intro D h a ha h₁
        have hm := (h.1.1.1 a ha).2.2
        have hne : a.2 ≠ n + 2 := fun h₂ =>
          h.2.2.2 ⟨trivial, trivial⟩ ((Prod.ext h₁ h₂ : a = (1, n + 2)) ▸ ha)
        omega)
      (fun _ => by omega)
  have he : Nat.card (Subtype (bounded (n + 2) True True)) = ccount n := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro D
    simp only [bounded, Inner, true_implies, and_self]
    tauto
  rw [he] at e
  simp_rw [quiet_inner_count] at e
  have hs (i : Fin n) : n + 2 - (i.val + 2) = (n - 1 - i.val) + 1 := by omega
  simpa only [ecount, hs, show n + 2 - 1 = n + 1 by omega] using e

private theorem zcount_zero : zcount 0 = 1 := by rw [zcount_eq]; decide

private noncomputable def ogf (f : ℕ → ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (f n : ℤ)

private theorem coeff_convolution (f g : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * (ogf f * ogf g)) =
      ((∑ i : Fin n, f i.val * g (n - 1 - i.val) : ℕ) : ℤ) := by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp
  | succ
    k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [ogf, PowerSeries.coeff_mk, Nat.succ_eq_add_one, add_tsub_cancel_right,
      Nat.cast_sum, Nat.cast_mul]
    exact (Fin.sum_univ_eq_sum_range (fun x => (f x : ℤ) * (g (k - x) : ℤ)) (k + 1)).symm

private theorem coeff_ogf (f : ℕ → ℕ) (n : ℕ) : PowerSeries.coeff n (ogf f) = (f n : ℤ) :=
  PowerSeries.coeff_mk ..

private theorem zig_system :
    let x : PowerSeries ℤ := PowerSeries.X
    let z := ogf zcount
    let e := ogf ecount
    let d := ogf ccount
    z = 1 + x * (z + x * (d * z)) ∧ e = z + x * (e * z) ∧ d = e + x * (e * e) := by
  let x : PowerSeries ℤ := PowerSeries.X
  let z := ogf zcount
  let e := ogf ecount
  let d := ogf ccount
  have hZ : z = 1 + x * (z + x * (d * z)) := by
    ext n
    cases n with
    | zero => simp [z, ogf, x, zcount_zero]
    | succ
      n =>
      simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_add, x,
        PowerSeries.coeff_succ_X_mul, z, d, coeff_convolution, coeff_ogf]
      exact_mod_cast zig_rec n
  have hE : e = z + x * (e * z) := by
    ext n
    simp only [e, z, x, map_add, coeff_convolution, coeff_ogf]
    exact_mod_cast left_rec n
  have hD : d = e + x * (e * e) := by
    ext n
    simp only [d, e, x, map_add, coeff_convolution, coeff_ogf]
    exact_mod_cast both_rec n
  exact ⟨hZ, hE, hD⟩

private theorem count_cubic :
    let X : PowerSeries ℤ := PowerSeries.X
    let Z : PowerSeries ℤ := PowerSeries.mk fun n => (zigzagStackCount n : ℤ)
    X ^ 2 * (X - 1) * Z ^ 3 + 2 * X * Z ^ 2 - (X + 1) * Z + 1 = 0 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let z := ogf zcount
  let e := ogf ecount
  let d := ogf ccount
  obtain ⟨hZ, hE, hD⟩ : z = 1 + x * (z + x * (d * z)) ∧
      e = z + x * (e * z) ∧ d = e + x * (e * e) := zig_system
  have he : x * e = x * z * (1 + x * e) := by linear_combination x * hE
  have hz : z = 1 + x * z + (x * e) ^ 2 := by
    linear_combination hZ + x ^ 2 * z * hD - x ^ 2 * e * hE
  have heq : z = (PowerSeries.mk fun n => (zigzagStackCount n : ℤ)) := by
    ext n
    simp [z, ogf, zcount_eq]
  dsimp only
  rw [← heq]
  change x ^ 2 * (x - 1) * z ^ 3 + 2 * x * z ^ 2 - (x + 1) * z + 1 = 0
  linear_combination -((1 - x * z) ^ 2) * hz - ((1 - x * z) * (x * e) + x * z) * he

end Zigzag

-- A regular linear stack may instead share its cut vertex. At this vertex the sum of the
-- remaining left and right degrees is at most one.
namespace Regular

open ArcCuts ArcDiagram Finset

private abbrev Reg (m n : ℕ) (D : Diagram) :=
  IsStack n D ∧ IsMRegular m D ∧ ∀ v, ldeg D v + rdeg D v ≤ 2

private theorem reg_iff (m n : ℕ) (D : Diagram) :
    Reg m n D ↔ IsStack n D ∧ IsMRegular m D ∧ IsLinear n D := by
  constructor
  · rintro ⟨hs, hm, hd⟩
    exact ⟨hs, hm, fun v _ => hd v⟩
  · rintro ⟨hs, hm, hd⟩
    refine ⟨hs, hm, fun v => ?_⟩
    by_cases hv : v ∈ Icc 1 n
    · exact hd _ hv
    · have h0 (f : ℕ × ℕ → ℕ) (h : ∀ a ∈ D, f a ∈ Icc 1 n) : degree f v D = 0 := by
        apply card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
        exact fun a ha he => hv (he ▸ h a ha)
      have hl :=
        h0 Prod.snd
          (fun a ha => by have := hs.1 a ha; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      have hr :=
        h0 Prod.fst
          (fun a ha => by have := hs.1 a ha; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      change degree Prod.snd v D + degree Prod.fst v D ≤ 2
      omega

private theorem sub_reg {m N k : ℕ} {D E : Diagram} (h : Reg m N D) (sub : E ⊆ D)
    (hc : ∀ a ∈ E, a.2 ≤ k) : Reg m k E := by
  refine
    ⟨⟨fun a ha => ⟨(h.1.1 _ (sub ha)).1, (h.1.1 _ (sub ha)).2.1, hc a ha⟩, fun a ha b hb =>
        h.1.2 a (sub ha) b (sub hb)⟩,
      fun a ha => h.2.1 a (sub ha), fun v => ?_⟩
  have hl : ldeg E v ≤ ldeg D v := card_le_card (filter_subset_filter _ sub)
  have hr : rdeg E v ≤ rdeg D v := card_le_card (filter_subset_filter _ sub)
  exact (Nat.add_le_add hl hr).trans (h.2.2 v)

private def tailPart (j : ℕ) (D : Diagram) :=
  D.filter fun a => j ≤ a.1
private abbrev Inner (m j : ℕ) (A : Diagram) :=
  Reg m j A ∧ (1, j) ∉ A
private abbrev Tail (m j N : ℕ) (B : Diagram) :=
  Reg m N B ∧ ∀ a ∈ B, j ≤ a.1

private theorem split_reg {m N j : ℕ} {D : Diagram} (h : Reg m N D) (ho : OpensTo D j) :
    Inner m j (middle j D) ∧
      Tail m j N (tailPart j D) ∧ glue j (middle j D) (tailPart j D) = D := by
  have cut (a : ℕ × ℕ) (ha : a ∈ D) : a.2 ≤ j ∨ j ≤ a.1 := by
    have := h.1.1 a ha
    have hnc := h.1.2 (1, j) ho.1 a ha
    by_cases he : a.1 = 1
    · exact Or.inl (ho.2 _ ha he)
    · simp only at hnc
      omega
  refine
    ⟨⟨sub_reg h ((erase_subset ..).trans (filter_subset ..))
          (fun a ha => (mem_filter.mp (mem_of_mem_erase ha)).2),
        by simp [middle]⟩,
      ⟨sub_reg h (filter_subset ..) (fun a ha => (h.1.1 a (mem_filter.mp ha).1).2.2),
        fun _ ha => (mem_filter.mp ha).2⟩,
      ?_⟩
  ext z
  simp only [glue, middle, tailPart, mem_union, mem_insert, mem_erase, mem_filter]
  constructor
  · rintro ((rfl | ⟨_, h, _⟩) | ⟨h, _⟩)
    · exact ho.1
    all_goals exact h
  · intro hz
    by_cases he : z = (1, j)
    · exact Or.inl (Or.inl he)
    · rcases cut z hz with hc | hc
      · exact Or.inl (Or.inr ⟨he, hz, hc⟩)
      · exact Or.inr ⟨hz, hc⟩

private theorem glue_open {m N j : ℕ} {A B : Diagram} (hj : 1 < j) (hA : Inner m j A)
    (hB : Tail m j N B) : OpensTo (glue j A B) j := by
  refine ⟨mem_union_left _ (mem_insert_self ..), ?_⟩
  rintro z hz he
  rcases mem_union.mp hz with hz | hz
  · rcases mem_insert.mp hz with rfl | hz
    · exact le_rfl
    · exact (hA.1.1.1 _ hz).2.2
  · have := hB.2 _ hz
    omega

private theorem recover_parts {m N j : ℕ} {A B : Diagram} (hj : 1 < j) (hA : Inner m j A)
    (hB : Tail m j N B) : middle j (glue j A B) = A ∧ tailPart j (glue j A B) = B := by
  constructor
  · ext z
    simp only [middle, glue, mem_erase, mem_filter, mem_union, mem_insert]
    constructor
    · rintro ⟨hne, (hz | hz) | hz, hc⟩
      · exact False.elim (hne hz)
      · exact hz
      · have := hB.2 _ hz
        have := (hB.1.1.1 _ hz).2.1
        omega
    · intro hz
      exact ⟨fun he => hA.2 (he ▸ hz), Or.inl (Or.inr hz), (hA.1.1.1 _ hz).2.2⟩
  · ext z
    simp only [tailPart, glue, mem_filter, mem_union, mem_insert]
    constructor
    · rintro ⟨(rfl | hz) | hz, hc⟩
      · simp only at hc
        omega
      · have := hA.1.1.1 _ hz
        omega
      · exact hz
    · intro hz
      exact ⟨Or.inr hz, hB.2 _ hz⟩

private theorem degree_glue {m N j : ℕ} {A B : Diagram} (hj : 1 < j) (hA : Inner m j A)
    (hB : Tail m j N B) (v : ℕ) :
    ldeg (glue j A B) v =
        (if v ≤ j then ldeg A v + (if j = v then 1 else 0) else ldeg B v) ∧
      rdeg (glue j A B) v =
        (if v < j then rdeg A v + (if 1 = v then 1 else 0) else rdeg B v) := by
  have hi (a : ℕ × ℕ) (ha : a ∈ insert (1, j) A) : a.1 < j ∧ a.2 ≤ j := by
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨hj, le_rfl⟩
    · have := hA.1.1.1 a ha
      omega
  constructor
  · change degree Prod.snd v (insert (1, j) A ∪ B) = _
    rw [union_degree Prod.snd (fun a ha => (hi a ha).2)
        (fun a ha => (hB.2 _ ha).trans_lt (hB.1.1.1 _ ha).2.1),
      degree_insert hA.2]
    rfl
  · change degree Prod.fst v (insert (1, j) A ∪ B) = _
    rw [union_degree (j := j - 1) Prod.fst (fun a ha => by have := (hi a ha).1; omega)
        (fun a ha => by have := hB.2 a ha; omega),
      degree_insert hA.2]
    simp only [show v ≤ j - 1 ↔ v < j by omega]
    rfl

private theorem ldeg_start {D : Diagram} {n : ℕ} (h : IsStack n D) : ldeg D 1 = 0 := by
  apply card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
  intro a ha he
  have := h.1 _ ha
  omega

private theorem reg_glue_iff {m N j : ℕ} {A B : Diagram} (hj : 1 < j) (hjn : j ≤ N)
    (hA : Inner m j A) (hB : Tail m j N B) :
    Reg m N (glue j A B) ↔ m ≤ j - 1 ∧ rdeg A 1 ≤ 1 ∧ ldeg A j + rdeg B j ≤ 1 := by
  have deg := degree_glue hj hA hB
  constructor
  · intro h
    have h₁ := h.2.2 1
    have hj' := h.2.2 j
    rw [(deg 1).2, ite_eq_left hj, ite_eq_left rfl] at h₁
    rw [(deg j).1, (deg j).2, ite_eq_left le_rfl, ite_eq_left rfl,
      ite_eq_right (lt_irrefl j)] at hj'
    exact ⟨h.2.1 _ (glue_open hj hA hB).1, by omega, by omega⟩
  · rintro ⟨hm, h₁, hc⟩
    have hi : IsStack j (insert (1, j) A) := by
      constructor
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ⟨le_rfl, hj, le_rfl⟩
        · exact hA.1.1.1 _ hz
      · rintro z hz w hw
        rcases mem_insert.mp hz with rfl | hz <;> rcases mem_insert.mp hw with rfl | hw
        · simp
        · have := hA.1.1.1 _ hw
          simp only
          omega
        · have := hA.1.1.1 _ hz
          simp only
          omega
        · exact hA.1.1.2 _ hz _ hw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro z hz
      rcases mem_union.mp hz with hz | hz
      · have h := hi.1 z hz
        exact ⟨h.1, h.2.1, h.2.2.trans hjn⟩
      · exact hB.1.1.1 _ hz
    · intro a ha b hb
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hi.2 _ ha _ hb
      · have := hi.1 _ ha
        have := hB.2 _ hb
        omega
      · have := hi.1 _ hb
        have := hB.2 _ ha
        omega
      · exact hB.1.1.2 _ ha _ hb
    · intro a ha
      rcases mem_union.mp ha with ha | ha
      · rcases mem_insert.mp ha with rfl | ha
        · exact hm
        · exact hA.1.2.1 _ ha
      · exact hB.1.2.1 _ ha
    · intro v
      rw [(deg v).1, (deg v).2]
      have hI := hA.1.2.2 v
      have hT := hB.1.2.2 v
      have hL := ldeg_start hA.1.1
      split_ifs <;> subst_vars <;> omega

private def bounded (m N : ℕ) (l r : Prop) (D : Diagram) :=
  Reg m N D ∧ (l → rdeg D 1 ≤ 1) ∧ (r → ldeg D N ≤ 1) ∧ (l ∧ r → (1, N) ∉ D)
private def headOk (m j : ℕ) (l : Prop) (A : Diagram) :=
  Inner m j A ∧ rdeg A 1 ≤ 1 ∧ (l → Quiet A)
private def footOk (m j N : ℕ) (r : Prop) (B : Diagram) :=
  Tail m j N B ∧ (r → ldeg B N ≤ 1)

private theorem bounds_glue {m N j : ℕ} {A B : Diagram} (hj : 1 < j) (hjn : j ≤ N)
    (hA : Inner m j A) (hB : Tail m j N B) (l r : Prop) (gap : r → j < N) :
    bounded m N l r (glue j A B) ↔
      m ≤ j - 1 ∧ headOk m j l A ∧ footOk m j N r B ∧ ldeg A j + rdeg B j ≤ 1 := by
  have hd := degree_glue hj hA hB
  have hR : rdeg (glue j A B) 1 = rdeg A 1 + 1 := by simpa [hj] using (hd 1).2
  have hL (hr : r) : ldeg (glue j A B) N = ldeg B N := by
    simpa [not_le.mpr (gap hr)] using (hd N).1
  constructor
  · rintro ⟨h, hl, hr, _⟩
    obtain ⟨hm, h₁, hc⟩ := (reg_glue_iff hj hjn hA hB).mp h
    refine
      ⟨hm, ⟨hA, h₁, fun h => (quiet_iff hA.1.1).mpr ?_⟩, ⟨hB, fun h => hL h ▸ hr h⟩, hc⟩
    have := hl h
    omega
  · rintro ⟨hm, ⟨_, h₁, hl⟩, ⟨_, hr⟩, hc⟩
    refine
      ⟨(reg_glue_iff hj hjn hA hB).mpr ⟨hm, h₁, hc⟩, fun h => ?_, fun h => hL h ▸ hr h, ?_⟩
    · rw [hR, (quiet_iff hA.1.1).mp (hl h)]
    · rintro ⟨_, hr⟩ he
      exact (not_le.mpr (gap hr)) ((glue_open hj hA hB).2 _ he rfl)

private abbrev PairOK (m j N : ℕ) (l r : Prop) (p : Diagram × Diagram) :=
  headOk m j l p.1 ∧ footOk m j N r p.2 ∧ ldeg p.1 j + rdeg p.2 j ≤ 1

private def edgeEquiv {m j N : ℕ} (hj : 1 < j) (hjn : j ≤ N) (hm : m ≤ j - 1) (l r : Prop)
    (gap : r → j < N) :
    { D // bounded m N l r D ∧ OpensTo D j } ≃ Subtype (PairOK m j N l r)
    where
  toFun
    D := by
    obtain ⟨hA, hB, he⟩ := split_reg D.2.1.1 D.2.2
    exact
      ⟨(middle j D, tailPart j D),
        ((bounds_glue hj hjn hA hB l r gap).mp (by rw [he]; exact D.2.1)).2⟩
  invFun
    p :=
    ⟨glue j p.1.1 p.1.2, (bounds_glue hj hjn p.2.1.1 p.2.2.1.1 l r gap).mpr ⟨hm, p.2⟩,
      glue_open hj p.2.1.1 p.2.2.1.1⟩
  left_inv D := Subtype.ext (split_reg D.2.1.1 D.2.2).2.2
  right_inv
    p :=
    Subtype.ext
      (Prod.ext (recover_parts hj p.2.1.1 p.2.2.1.1).1
        (recover_parts hj p.2.1.1 p.2.2.1.1).2)

private def sharedEquiv (m j N : ℕ) (l r : Prop) :
    Subtype (PairOK m j N l r) ≃
      ({ A // headOk m j l A ∧ ldeg A j ≤ 1 } × { B // footOk m j N r B ∧ rdeg B j = 0 }) ⊕
        ({ A // headOk m j l A ∧ ldeg A j = 0 } × { B // footOk m j N r B ∧ rdeg B j = 1 })
    where
  toFun
    p :=
    if h : rdeg p.1.2 j = 0 then
      .inl (⟨p.1.1, p.2.1, by have := p.2.2.2; omega⟩, ⟨p.1.2, p.2.2.1, h⟩)
    else
      .inr
        (⟨p.1.1, p.2.1, by have := p.2.2.2; omega⟩,
          ⟨p.1.2, p.2.2.1, by have := p.2.2.2; omega⟩)
  invFun
    | .inl (a, b) => ⟨(a.1, b.1), a.2.1, b.2.1, by rw [b.2.2, add_zero]; exact a.2.2⟩
    | .inr (a, b) => ⟨(a.1, b.1), a.2.1, b.2.1, by rw [a.2.2, b.2.2]⟩
  left_inv p := by by_cases h : rdeg p.1.2 j = 0 <;> simp [h]
  right_inv := by
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · simp [b.2.2]
    · simp [b.2.2]

private def Window (m k n a b : ℕ) (ban : Prop) (D : Diagram) :=
  Reg m n D ∧
    (∀ z ∈ D, k < z.1) ∧ rdeg D (k + 1) ≤ a ∧ ldeg D n ≤ b ∧ (ban → (k + 1, n) ∉ D)
private noncomputable def C (m n a b : ℕ) (ban : Prop) :=
  Nat.card (Subtype (Window m 0 n a b ban))

private theorem after_translate (m k n : ℕ) (D : Diagram) :
    Reg m (k + n) (translate k D) ∧ (∀ a ∈ translate k D, k < a.1) ↔ Reg m n D := by
  have mem (a : ℕ × ℕ) (ha : a ∈ D) : translateArc k a ∈ translate k D :=
    mem_image_of_mem _ ha
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      have h' := h.1.1 _ (mem _ ha)
      have h'' := hs _ (mem _ ha)
      simp only [translateArc] at h' h''
      omega
    · intro a ha b hb
      simpa [translateArc] using h.1.2 _ (mem _ ha) _ (mem _ hb)
    · intro a ha
      simpa [translateArc, Nat.add_sub_add_left] using h.2.1 _ (mem _ ha)
    · intro v
      obtain ⟨hl, hr⟩ := shift_degrees D k v
      simpa only [hl, hr] using h.2.2 (k + v)
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      have := h.1.1 _ hz
      simp only [translateArc]
      omega
    · intro a ha b hb
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
      simpa [translateArc] using h.1.2 _ hz _ hw
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      simpa [translateArc, Nat.add_sub_add_left] using h.2.1 z hz
    · intro v
      by_cases hc : k ≤ v
      · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hc
        obtain ⟨hl, hr⟩ := shift_degrees D k w
        simpa only [hl, hr] using h.2.2 w
      · have no (f : ℕ × ℕ → ℕ) (hf : ∀ a, k ≤ f (translateArc k a)) :
          ((translate k D).filter fun a => f a = v) = ∅ := by
          apply filter_eq_empty_iff.mpr
          rintro a ha he
          obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
          exact hc (he ▸ hf z)
        simp [ldeg, rdeg, no Prod.snd (fun _ => Nat.le_add_right ..),
          no Prod.fst (fun _ => Nat.le_add_right ..)]
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      have := h.1.1 _ hz
      simp only [translateArc]
      omega

private theorem unshift_back {m k N : ℕ} {D : Diagram} (h : Reg m N D)
    (hs : ∀ a ∈ D, k < a.1) : translate k (untranslate k D) = D := by
  have inv (a : ℕ × ℕ) (ha : a ∈ D) : translateArc k (a.1 - k, a.2 - k) = a := by
    have := hs a ha
    have := h.1.1 a ha
    apply Prod.ext <;> simp only [translateArc] <;> omega
  ext z
  constructor
  · intro hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    simpa [inv a ha] using ha
  · intro hz
    exact mem_image.mpr ⟨_, mem_image_of_mem _ hz, inv z hz⟩

private theorem window_shift {m k n a b : ℕ} (ban : Prop) (D : Diagram) :
    Window m k (k + n) a b ban (translate k D) ↔ Window m 0 n a b ban D := by
  have hspan : (k + 1, k + n) ∈ translate k D ↔ (1, n) ∈ D := by
    change translateArc k (1, n) ∈ D.image (translateArc k) ↔ _
    constructor
    · intro hz
      obtain ⟨a, ha, he⟩ := mem_image.mp hz
      exact (translate_inj k he) ▸ ha
    · exact mem_image_of_mem _
  have h1 := (shift_degrees D k 1).2
  have hn := (shift_degrees D k n).1
  unfold Window
  rw [h1, hn, hspan]
  constructor
  · rintro ⟨h, hs, hl, hr, hf⟩
    have h' := (after_translate m k n D).mp ⟨h, hs⟩
    exact ⟨h', fun a ha => (h'.1.1 a ha).1, hl, hr, hf⟩
  · rintro ⟨h, _, hl, hr, hf⟩
    obtain ⟨h', hs⟩ := (after_translate m k n D).mpr h
    exact ⟨h', hs, hl, hr, hf⟩

private theorem window_count (m k N a b : ℕ) (ban : Prop) (hk : k ≤ N) :
    Nat.card (Subtype (Window m k N a b ban)) = C m (N - k) a b ban := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  symm
  apply Nat.card_congr
  exact
    { toFun := fun D => ⟨translate k D.1, (window_shift ban D.1).mpr D.2⟩,
      invFun := fun E =>
        ⟨untranslate k E.1,
          (window_shift ban _).mp (by rw [unshift_back E.2.1 E.2.2.1]; exact E.2)⟩,
      left_inv := fun D => Subtype.ext (untranslate_translate k D.1),
      right_inv := fun D => Subtype.ext (unshift_back D.2.1 D.2.2.1) }

private theorem deg_zero (f : ℕ × ℕ → ℕ) (v : ℕ) (D : Diagram) :
    degree f v D = 0 ↔ ∀ a ∈ D, f a ≠ v := by
  simp only [degree, card_eq_zero, filter_eq_empty_iff]

private theorem clear_left (m k N b : ℕ) (ban : Prop) (D : Diagram) :
    Window m k N 0 b ban D ↔ Window m (k + 1) N 2 b False D := by
  constructor
  · rintro ⟨h, hs, hz, hr, _⟩
    have he := (deg_zero Prod.fst (k + 1) D).mp (Nat.eq_zero_of_le_zero hz)
    refine ⟨h, fun a ha => ?_, by have := h.2.2 (k + 1 + 1); omega, hr, False.elim⟩
    have := hs a ha
    have := he a ha
    omega
  · rintro ⟨h, hs, _, hr, _⟩
    have hz : degree Prod.fst (k + 1) D = 0 := (deg_zero ..).mpr (fun a ha => (hs _ ha).ne')
    exact
      ⟨h, fun a ha => (hs _ ha).le.trans' (by omega), hz.le, hr, fun _ ha =>
        (lt_irrefl _) (hs _ ha)⟩

private theorem clear_right (m k n a : ℕ) (ban : Prop) (D : Diagram) :
    Window m k (n + 1) a 0 ban D ↔ Window m k n a 2 False D := by
  constructor
  · rintro ⟨h, hs, hl, hz, _⟩
    have he := (deg_zero Prod.snd (n + 1) D).mp (Nat.eq_zero_of_le_zero hz)
    refine
      ⟨sub_reg h (Subset.rfl) (fun z ha => ?_), hs, hl, by have := h.2.2 n; omega,
        False.elim⟩
    have := (h.1.1 _ ha).2.2
    have := he z ha
    omega
  · rintro ⟨h, hs, hl, _, _⟩
    have he (z : ℕ × ℕ) (hz : z ∈ D) : z.2 ≠ n + 1 := by have := (h.1.1 _ hz).2.2; omega
    exact
      ⟨sub_reg h Subset.rfl (fun z ha => (h.1.1 _ ha).2.2.step), hs, hl,
        ((deg_zero ..).mpr he).le, fun _ hp => he _ hp rfl⟩

private theorem C_left_zero (m n b : ℕ) (hn : 1 ≤ n) (ban : Prop) :
    C m n 0 b ban = C m (n - 1) 2 b False := by
  change Nat.card (Subtype _) = _
  rw [Nat.card_congr (Equiv.subtypeEquivRight (clear_left m 0 n b ban)),
    window_count _ 1 _ _ _ _ hn]

private theorem C_right_zero (m n a : ℕ) (ban : Prop) :
    C m (n + 1) a 0 ban = C m n a 2 False :=
  Nat.card_congr (Equiv.subtypeEquivRight (clear_right m 0 n a ban))

private theorem reflect_reg {m n : ℕ} {D : Diagram} (h : Reg m n D) :
    Reg m n (reflect n D) := by
  apply (reg_iff ..).mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    have := h.1.1 _ hb
    simp only [reflectArc]
    omega
  · rintro a ha b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
    have h₁ := h.1.1 _ hz
    have h₂ := h.1.1 _ hw
    have hc := h.1.2 w hw z hz
    simp only [reflectArc]
    omega
  · rintro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    have h₁ := h.1.1 _ hz
    have h₂ := h.2.1 _ hz
    simp only [reflectArc]
    omega
  · intro v hv
    obtain ⟨hvL, hvR⟩ := mem_Icc.mp hv
    let w := n + 1 - v
    have hw : w ≤ n := by dsimp [w]; omega
    have he : n + 1 - w = v := by dsimp [w]; omega
    obtain ⟨hl, hr⟩ := reflect_degrees h.1 w hw
    rw [he] at hl hr
    rw [hl, hr, add_comm]
    exact h.2.2 w

private theorem reflect_full {m n a b : ℕ} {D : Diagram} (hn : 1 ≤ n)
    (h : Window m 0 n a b False D) : Window m 0 n b a False (reflect n D) := by
  have hg := reflect_reg h.1
  have hl := (reflect_degrees h.1.1 n le_rfl).2
  have hr := (reflect_degrees h.1.1 1 hn).1
  refine ⟨hg, fun z hz => (hg.1.1 z hz).1, ?_, ?_, False.elim⟩
  · simpa using hl.trans_le h.2.2.2.1
  · simpa using hr.trans_le h.2.2.1

private theorem C_sym (m n a b : ℕ) (hn : 1 ≤ n) : C m n a b False = C m n b a False := by
  apply Nat.card_congr
  exact
    { toFun := fun D => ⟨_, reflect_full hn D.2⟩,
      invFun := fun D => ⟨_, reflect_full hn D.2⟩,
      left_inv := fun D => Subtype.ext (reflect_twice D.2.1.1),
      right_inv := fun D => Subtype.ext (reflect_twice D.2.1.1) }

private noncomputable def lim (l : Prop) :=
  if Classical.propDecidable l |>.decide then 1 else 2
private noncomputable def remCap (l : Prop) :=
  if Classical.propDecidable l |>.decide then 0 else 1

private theorem lim_spec {v : ℕ} (l : Prop) : v ≤ lim l ↔ v ≤ 2 ∧ (l → v ≤ 1) := by
  classical
  by_cases h : l <;> simp [lim, h]
  omega

private theorem rem_spec {v : ℕ} (l : Prop) : v ≤ remCap l ↔ v ≤ 1 ∧ (l → v = 0) := by
  classical
  by_cases h : l <;> simp [remCap, h]
  omega

private theorem head_window (m j t : ℕ) (l : Prop) (D : Diagram) :
    headOk m j l D ∧ ldeg D j ≤ t ↔ Window m 0 j (remCap l) t True D := by
  constructor
  · rintro ⟨⟨⟨h, hn⟩, hr, hq⟩, hl⟩
    exact
      ⟨h, fun a ha => (h.1.1 _ ha).1,
        (rem_spec l).mpr ⟨hr, fun he => (quiet_iff h.1).mp (hq he)⟩, hl, fun _ => hn⟩
  · rintro ⟨h, _, hc, hd, hn⟩
    obtain ⟨h₁, h₂⟩ := (rem_spec l).mp hc
    exact ⟨⟨⟨h, hn trivial⟩, h₁, fun he => (quiet_iff h.1).mpr (h₂ he)⟩, hd⟩

private theorem foot_window (m j N t : ℕ) (hj : 1 < j) (r : Prop) (D : Diagram) :
    footOk m j N r D ∧ rdeg D j ≤ t ↔ Window m (j - 1) N t (lim r) False D := by
  have e : j - 1 + 1 = j := by omega
  constructor
  · rintro ⟨⟨⟨h, hj'⟩, hr⟩, hl⟩
    refine
      ⟨h, fun a ha => by have := hj' _ ha; omega, e ▸ hl, (lim_spec r).mpr ⟨?_, hr⟩,
        False.elim⟩
    have := h.2.2 N
    omega
  · rintro ⟨h, hs, hl, hr, _⟩
    exact ⟨⟨⟨h, fun a ha => by have := hs _ ha; omega⟩, ((lim_spec r).mp hr).2⟩, e ▸ hl⟩

private theorem bounded_window (m N : ℕ) (l r : Prop) (D : Diagram) :
    bounded m N l r D ↔ Window m 0 N (lim l) (lim r) (l ∧ r) D := by
  constructor
  · rintro ⟨h, hl, hr, hf⟩
    exact
      ⟨h, fun a ha => (h.1.1 _ ha).1,
        (lim_spec l).mpr ⟨by change rdeg D 1 ≤ 2; have := h.2.2 1; omega, hl⟩,
        (lim_spec r).mpr ⟨by have := h.2.2 N; omega, hr⟩, hf⟩
  · rintro ⟨h, _, hl, hr, hf⟩
    exact ⟨h, ((lim_spec l).mp hl).2, ((lim_spec r).mp hr).2, hf⟩

private theorem quiet_window (m N : ℕ) (l r : Prop) (D : Diagram) :
    bounded m N l r D ∧ Quiet D ↔ Window m 1 N 2 (lim r) False D := by
  rw [← clear_left m 0 N (lim r) (l ∧ r) D]
  constructor
  · rintro ⟨h, hq⟩
    obtain ⟨hs, hf, _, hr, hb⟩ := (bounded_window _ _ _ _ _).mp h
    exact ⟨hs, hf, ((quiet_iff hs.1).mp hq).le, hr, hb⟩
  · rintro ⟨hs, hf, hz, hr, hb⟩
    exact
      ⟨(bounded_window ..).mpr ⟨hs, hf, hz.trans (Nat.zero_le _), hr, hb⟩,
        (quiet_iff hs.1).mpr (Nat.eq_zero_of_le_zero hz)⟩

private noncomputable abbrev cnt (P : Diagram → Prop) : ℤ :=
  Nat.card (Subtype P)
private theorem cnt_congr {P Q : Diagram → Prop} (e : ∀ D, P D ↔ Q D) : cnt P = cnt Q :=
  congrArg (fun x : ℕ => (x : ℤ)) (Nat.card_congr (Equiv.subtypeEquivRight e))

private theorem cnt_split {n : ℕ} {P : Diagram → Prop} (Q : Diagram → Prop)
    (h : ∀ D, P D → IsStack n D) :
    cnt P = cnt (fun D => P D ∧ Q D) + cnt (fun D => P D ∧ ¬Q D) := by
  classical
  let fin : Finite (Subtype P) := finite_diagrams h
  let f : Subtype P → Prop := fun x => Q x.1
  have e := Nat.card_congr (Equiv.sumCompl f).symm
  rw [Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => ¬Q x))] at e
  exact_mod_cast e

private theorem fiber (m j N : ℕ) (hj : 1 < j) (hjn : j ≤ N) (l r : Prop)
    (gap : r → j < N) :
    cnt (fun D => bounded m N l r D ∧ OpensTo D j) =
      if m ≤ j - 1 then
        (C m j (remCap l) 1 True : ℤ) * C m (N - j) 2 (lim r) False +
          (C m (j - 1) (remCap l) 2 False : ℤ) *
            ((C m (N - j + 1) 1 (lim r) False : ℤ) - C m (N - j) 2 (lim r) False)
      else 0 := by
  classical
  by_cases hm : m ≤ j - 1
  · rw [ite_eq_left hm]
    let H := headOk m j l
    let T := footOk m j N r
    let I (A : Diagram) := H A ∧ ldeg A j ≤ 1
    let I₀ (A : Diagram) := H A ∧ ldeg A j = 0
    let B₀ (B : Diagram) := T B ∧ rdeg B j = 0
    let B₁ (B : Diagram) := T B ∧ rdeg B j = 1
    let fI : Finite (Subtype I) := finite_diagrams (fun _ h => h.1.1.1.1)
    let fI₀ : Finite (Subtype I₀) := finite_diagrams (fun _ h => h.1.1.1.1)
    let fB₀ : Finite (Subtype B₀) := finite_diagrams (fun _ h => h.1.1.1.1)
    let fB₁ : Finite (Subtype B₁) := finite_diagrams (fun _ h => h.1.1.1.1)
    have e := Nat.card_congr ((edgeEquiv hj hjn hm l r gap).trans (sharedEquiv m j N l r))
    change _ = Nat.card ((Subtype I × Subtype B₀) ⊕ (Subtype I₀ × Subtype B₁)) at e
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod] at e
    have e' :
      cnt (fun D => bounded m N l r D ∧ OpensTo D j) = cnt I * cnt B₀ + cnt I₀ * cnt B₁ :=
      by exact_mod_cast e
    have hi : cnt I = (C m j (remCap l) 1 True : ℤ) := cnt_congr (head_window m j 1 l)
    have hi₀ : cnt I₀ = (C m (j - 1) (remCap l) 2 False : ℤ) := by
      have :=
        cnt_congr
          (fun D =>
            (show I₀ D ↔ Window m 0 j (remCap l) 0 True D by
              simpa [I₀, H] using head_window m j 0 l D))
      rw [this]
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact_mod_cast C_right_zero m v (remCap l) True
    have bcnt (t : ℕ) :
      cnt (fun B => T B ∧ rdeg B j ≤ t) = (C m (N - j + 1) t (lim r) False : ℤ) := by
      rw [cnt_congr (foot_window m j N t hj r)]
      have hc := window_count m (j - 1) N t (lim r) False (by omega)
      rw [show N - (j - 1) = N - j + 1 by omega] at hc
      exact_mod_cast hc
    have hb₀ : cnt B₀ = (C m (N - j) 2 (lim r) False : ℤ) := by
      have h := bcnt 0
      simp only [Nat.le_zero] at h
      rw [show cnt B₀ = _ from h]
      exact_mod_cast C_left_zero m (N - j + 1) (lim r) (by omega) False
    have hb₁ :
      cnt B₁ = (C m (N - j + 1) 1 (lim r) False : ℤ) - C m (N - j) 2 (lim r) False := by
      have ht :=
        cnt_split (P := fun B => T B ∧ rdeg B j ≤ 1) (fun B => rdeg B j = 0)
          (fun _ h => h.1.1.1.1)
      have h₀ : cnt (fun B => (T B ∧ rdeg B j ≤ 1) ∧ rdeg B j = 0) = cnt B₀ :=
        cnt_congr
          (fun B =>
            by
            change ((T B ∧ rdeg B j ≤ 1) ∧ rdeg B j = 0) ↔ T B ∧ rdeg B j = 0
            constructor
            · exact fun h => ⟨h.1.1, h.2⟩
            · rintro ⟨h, he⟩; exact ⟨⟨h, by omega⟩, he⟩)
      have h₁ : cnt (fun B => (T B ∧ rdeg B j ≤ 1) ∧ ¬rdeg B j = 0) = cnt B₁ :=
        cnt_congr
          (fun B =>
            by
            change ((T B ∧ rdeg B j ≤ 1) ∧ rdeg B j ≠ 0) ↔ T B ∧ rdeg B j = 1
            constructor
            · rintro ⟨⟨h, hle⟩, hne⟩; exact ⟨h, by omega⟩
            · rintro ⟨h, he⟩; exact ⟨⟨h, by omega⟩, by omega⟩)
      rw [bcnt 1, h₀, h₁, hb₀] at ht
      omega
    rwa [hi, hi₀, hb₀, hb₁] at e'
  · rw [ite_eq_right hm]
    let empty : IsEmpty { D // bounded m N l r D ∧ OpensTo D j } :=
      ⟨fun D => hm (D.2.1.1.2.1 _ D.2.2.1)⟩
    simp [cnt]

private theorem master (m N k : ℕ) (l r : Prop) (hN : k + 1 ≤ N)
    (cap : ∀ D, bounded m N l r D → ∀ a ∈ D, a.1 = 1 → a.2 ≤ k + 1) (gap : r → k + 1 < N) :
    (C m N (lim l) (lim r) (l ∧ r) : ℤ) =
      C m (N - 1) 2 (lim r) False +
        ∑ i : Fin k,
          if m ≤ i.val + 1 then
            (C m (i.val + 2) (remCap l) 1 True : ℤ) *
                C m (N - (i.val + 2)) 2 (lim r) False +
              (C m (i.val + 1) (remCap l) 2 False : ℤ) *
                ((C m (N - (i.val + 2) + 1) 1 (lim r) False : ℤ) -
                  C m (N - (i.val + 2)) 2 (lim r) False)
          else 0 := by
  have tc := tag_count (fun _ h => h.1.1) cap
  have he := congrArg (fun v : ℕ => (v : ℤ)) tc
  push_cast at he
  change
    cnt (bounded m N l r) =
      cnt (fun D => bounded m N l r D ∧ Quiet D) +
        ∑ i : Fin k, cnt (fun D => bounded m N l r D ∧ OpensTo D (i.val + 2)) at he
  rw [cnt_congr (bounded_window m N l r), cnt_congr (quiet_window m N l r)] at he
  change
    (C m N (lim l) (lim r) (l ∧ r) : ℤ) =
      ((Nat.card (Subtype (Window m 1 N 2 (lim r) False)) : ℕ) : ℤ) + _ at he
  rw [window_count _ 1 _ _ _ _ (by omega)] at he
  rw [he]
  congr 1
  apply sum_congr rfl
  intro i _
  simpa only [show i.val + 2 - 1 = i.val + 1 by omega] using
    fiber m (i.val + 2) N (by omega) (by omega) l r (fun hr => by have := gap hr; omega)

private noncomputable abbrev Rn (m n : ℕ) : ℤ :=
  C m n 2 2 False
private noncomputable abbrev En (m n : ℕ) : ℤ :=
  C m (n + 1) 2 1 False
private noncomputable abbrev Dn (m n : ℕ) : ℤ :=
  C m (n + 2) 1 1 True
private noncomputable abbrev Jn (m n : ℕ) : ℤ :=
  C m (n + 2) 1 1 False

private theorem cap2_right (m i : ℕ) : C m (i + 1) 1 2 False = C m (i + 1) 2 1 False :=
  C_sym m (i + 1) 1 2 (by omega)

private theorem r_rec (m n : ℕ) :
    Rn m (n + 1) =
      Rn m n +
        ∑ i : Fin n,
          if m ≤ i.val + 1 then
            Dn m i * Rn m (n - 1 - i) + En m i * (En m (n - 1 - i) - Rn m (n - 1 - i))
          else 0 := by
  have e :=
    master m (n + 1) n False False le_rfl (fun _ h a ha _ => (h.1.1.1 _ ha).2.2) False.elim
  have hidx (i : Fin n) : n + 1 - (i.val + 2) = n - 1 - i := by omega
  simpa [Rn, En, Dn, lim, remCap, hidx, cap2_right] using e

private theorem e_rec (m n : ℕ) :
    En m n =
      Rn m n +
        ∑ i : Fin n,
          if m ≤ i.val + 1 then
            En m i * Rn m (n - 1 - i) + Rn m i * (En m (n - 1 - i) - Rn m (n - 1 - i))
          else 0 := by
  have e :=
    master m (n + 1) n True False le_rfl (fun _ h a ha _ => (h.1.1.1 _ ha).2.2) False.elim
  have hidx (i : Fin n) : n + 1 - (i.val + 2) = n - 1 - i := by omega
  have h₁ (i : ℕ) : C m (i + 2) 0 1 True = C m (i + 1) 2 1 False := by
    simpa only [show i + 2 - 1 = i + 1 by omega] using
      C_left_zero m (i + 2) 1 (by omega) True
  have h₂ (i : ℕ) : C m (i + 1) 0 2 False = C m i 2 2 False := by
    simpa using C_left_zero m (i + 1) 2 (by omega) False
  simpa [Rn, En, lim, remCap, hidx, cap2_right, h₁, h₂] using e

private theorem d_rec (m n : ℕ) :
    Dn m n =
      En m n +
        ∑ i : Fin n,
          if m ≤ i.val + 1 then
            En m i * En m (n - 1 - i) + Rn m i * (Jn m (n - 1 - i) - En m (n - 1 - i))
          else 0 := by
  have e :=
    master m (n + 2) n True True (by omega)
      (by
        intro D h a ha he
        have := (h.1.1.1 _ ha).2.2
        have hn : a.2 ≠ n + 2 := fun h₂ =>
          h.2.2.2 ⟨trivial, trivial⟩ ((Prod.ext he h₂ : a = (1, n + 2)) ▸ ha)
        omega)
      (fun _ => by omega)
  have hidx (i : Fin n) : n + 2 - (i.val + 2) = (n - 1 - i) + 1 := by omega
  have h₁ (i : ℕ) : C m (i + 2) 0 1 True = C m (i + 1) 2 1 False := by
    simpa only [show i + 2 - 1 = i + 1 by omega] using
      C_left_zero m (i + 2) 1 (by omega) True
  have h₂ (i : ℕ) : C m (i + 1) 0 2 False = C m i 2 2 False := by
    simpa using C_left_zero m (i + 1) 2 (by omega) False
  simpa [Rn, En, Dn, Jn, lim, remCap, hidx, h₁, h₂, show n + 2 - 1 = n + 1 by omega] using e

private theorem Rn_provider (m n : ℕ) : Rn m n = (linearStackCount m n : ℤ) := by
  classical
  let s := (diagrams n).filter (fun D => IsStack n D ∧ IsMRegular m D ∧ IsLinear n D)
  have hw (D : Diagram) : Window m 0 n 2 2 False D ↔ D ∈ s := by
    constructor
    · intro h
      exact mem_filter.mpr ⟨mem_diagrams h.1.1, (reg_iff m n D).mp h.1⟩
    · intro hd
      have h := (reg_iff m n D).mpr (mem_filter.mp hd).2
      refine ⟨h, fun a ha => (h.1.1 _ ha).1, ?_, ?_, False.elim⟩
      · have := h.2.2 1
        change rdeg D 1 ≤ 2
        omega
      · have := h.2.2 n
        omega
  have he : Nat.card (Subtype (Window m 0 n 2 2 False)) = s.card :=
    (Nat.card_congr (Equiv.subtypeEquivRight hw)).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe s))
  exact_mod_cast he

private theorem empty_reg (m n : ℕ) : Reg m n ∅ := by
  simp [Reg, IsStack, IsMRegular, ldeg, rdeg]

private theorem C_short {m n : ℕ} (a b : ℕ) (ban : Prop) (hn : n ≤ m) : C m n a b ban = 1 := by
  have hf (D : Diagram) : Window m 0 n a b ban D ↔ D ∈ ({∅} : Finset Diagram) := by
    rw [mem_singleton]
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hs := h.1.1.1 e he
      have hr := h.1.2.1 e he
      omega
    · rintro rfl
      exact ⟨empty_reg m n, by simp, by simp [rdeg], by simp [ldeg], by simp⟩
  have e := Nat.card_congr (Equiv.subtypeEquivRight hf)
  change Nat.card (Subtype _) = 1
  rw [e, Nat.card_eq_fintype_card, Fintype.card_coe, card_singleton]

private def spanEquiv {m N : ℕ} (hn : 1 < N) (hm : m ≤ N - 1) :
    { D // Window m 0 N 1 1 False D ∧ (1, N) ∈ D } ≃ Subtype (Window m 0 N 0 0 True)
    where
  toFun
    D := by
    let a := D.1.erase (1, N)
    have hs : a ⊆ D.1 := erase_subset ..
    have hg := sub_reg D.2.1.1 hs (fun z hz => (D.2.1.1.1.1 _ (hs hz)).2.2)
    have he : insert (1, N) a = D.1 := insert_erase D.2.2
    have hn' : (1, N) ∉ a := by simp [a]
    have h₁ := degree_insert hn' Prod.fst 1
    have h₂ := degree_insert hn' Prod.snd N
    rw [he] at h₁ h₂
    simp only [ite_true] at h₁ h₂
    change rdeg D.1 1 = rdeg a 1 + 1 at h₁
    change ldeg D.1 N = ldeg a N + 1 at h₂
    have hl : rdeg D.1 1 ≤ 1 := D.2.1.2.2.1
    have hr := D.2.1.2.2.2.1
    exact
      ⟨a, hg, fun z hz => (hg.1.1 _ hz).1, by change rdeg a 1 ≤ 0; omega, by omega, fun _ =>
        hn'⟩
  invFun
    A := by
    have hI : Inner m N A.1 := ⟨A.2.1, A.2.2.2.2.2 trivial⟩
    have hT : Tail m N N ∅ := ⟨empty_reg .., by simp⟩
    have hl : rdeg A.1 1 = 0 := Nat.eq_zero_of_le_zero A.2.2.2.1
    have hr : ldeg A.1 N = 0 := Nat.eq_zero_of_le_zero A.2.2.2.2.1
    have hg := (reg_glue_iff hn le_rfl hI hT).mpr ⟨hm, by omega, by simp [hr, rdeg]⟩
    rw [glue, union_empty] at hg
    refine
      ⟨insert (1, N) A.1, ⟨hg, fun z hz => (hg.1.1 _ hz).1, ?_, ?_, False.elim⟩,
        mem_insert_self ..⟩
    · change degree Prod.fst 1 (insert (1, N) A.1) ≤ 1
      rw [degree_insert hI.2]
      change rdeg A.1 1 + 1 ≤ 1
      omega
    · change degree Prod.snd N (insert (1, N) A.1) ≤ 1
      rw [degree_insert hI.2, ite_eq_left rfl]
      change ldeg A.1 N + 1 ≤ 1
      omega
  left_inv D := Subtype.ext (insert_erase D.2.2)
  right_inv A := Subtype.ext (erase_insert (A.2.2.2.2.2 trivial))

private def tr (m : ℕ) (f : ℕ → ℤ) (n : ℕ) :=
  if m ≤ n + 1 then f n else 0

private theorem j_rec (m n : ℕ) : Jn m n = Dn m n + tr m (Rn m) n := by
  let P := Window m 0 (n + 2) 1 1 False
  have h := cnt_split (P := P) (fun D => (1, n + 2) ∉ D) (fun _ h => h.1.1)
  have h₁ : cnt (fun D => P D ∧ (1, n + 2) ∉ D) = Dn m n :=
    cnt_congr
      (fun D =>
        by
        change
          (Window m 0 (n + 2) 1 1 False D ∧ (1, n + 2) ∉ D) ↔ Window m 0 (n + 2) 1 1 True D
        simp [Window, and_assoc])
  have h₂ : cnt (fun D => P D ∧ ¬(1, n + 2) ∉ D) = cnt (fun D => P D ∧ (1, n + 2) ∈ D) :=
    cnt_congr (fun _ => by simp)
  rw [h₁, h₂] at h
  change cnt P = Dn m n + _
  rw [h]
  congr 1
  by_cases hc : m ≤ n + 1
  · rw [tr, ite_eq_left hc]
    have e := Nat.card_congr (spanEquiv (N := n + 2) (by omega) (m := m) (by omega))
    change _ = C m (n + 2) 0 0 True at e
    rw [C_right_zero m (n + 1) 0 True, C_left_zero m (n + 1) 2 (by omega) False] at e
    simpa [cnt, P, Rn] using congrArg (fun v : ℕ => (v : ℤ)) e
  · rw [tr, ite_eq_right hc]
    let he : IsEmpty { D // P D ∧ (1, n + 2) ∈ D } :=
      ⟨fun D => by
        have := D.2.1.1.2.1 _ D.2.2
        simp only at this
        omega⟩
    simp [cnt]

private noncomputable abbrev seriesZ (f : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk f

private theorem ser_sub (f g : ℕ → ℤ) :
    seriesZ (fun n => f n - g n) = seriesZ f - seriesZ g := by
  ext n
  simp [seriesZ]

private theorem ser_trim {m : ℕ} {f : ℕ → ℤ} (short : ∀ n, n + 1 < m → f n = 1) :
    seriesZ (tr m f) = seriesZ f - ∑ i ∈ range (m - 1), PowerSeries.X ^ i := by
  ext n
  simp only [map_sub, map_sum, PowerSeries.coeff_X_pow, seriesZ, PowerSeries.coeff_mk]
  by_cases h : m ≤ n + 1
  · have h' : ¬n < m - 1 := by omega
    simp [tr, h, Finset.sum_ite_eq, h']
  · have h' : n < m - 1 := by omega
    simp [tr, h, Finset.sum_ite_eq, h', short n (by omega)]

private theorem convZ (f g : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * (seriesZ f * seriesZ g)) =
      ∑ i : Fin n, f i * g (n - 1 - i) := by
  cases n with
  | zero => simp
  | succ
    n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [seriesZ, PowerSeries.coeff_mk, Nat.succ_sub_one]
    exact (Fin.sum_univ_eq_sum_range (fun j => f j * g (n - j)) (n + 1)).symm

private theorem double_conv (m : ℕ) (a b c d e : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X *
          (seriesZ (tr m a) * seriesZ b + seriesZ (tr m c) * (seriesZ d - seriesZ e))) =
      ∑ i : Fin n,
        if m ≤ i.val + 1 then a i * b (n - 1 - i) + c i * (d (n - 1 - i) - e (n - 1 - i))
        else 0 := by
  rw [mul_add, map_add, ← ser_sub, convZ, convZ, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : m ≤ i.val + 1 <;> simp [tr, h]

private theorem boundary_series (m : ℕ) (_hm : 2 ≤ m) :
    let r := seriesZ (Rn m)
    let e := seriesZ (En m)
    let d := seriesZ (Dn m)
    let x : PowerSeries ℤ := PowerSeries.X
    let s := ∑ i ∈ range (m - 1), x ^ i
    (r = 1 + x * r + x ^ 2 * (d - s) * r + x ^ 2 * (e - s) * (e - r)) ∧
      (e = r + x * (e - s) * r + x * (r - s) * (e - r)) ∧
        (d = e + x * (e - s) * e + x * (r - s) * (d + (r - s) - e)) := by
  let r := seriesZ (Rn m)
  let e := seriesZ (En m)
  let d := seriesZ (Dn m)
  let j := seriesZ (Jn m)
  let x : PowerSeries ℤ := PowerSeries.X
  let s := ∑ i ∈ range (m - 1), x ^ i
  have trR : seriesZ (tr m (Rn m)) = r - s :=
    ser_trim
      (fun n hn => by change (C m n 2 2 False : ℤ) = 1; rw [C_short _ _ _ (by omega)]; rfl)
  have trE : seriesZ (tr m (En m)) = e - s :=
    ser_trim
      (fun n hn => by
        change (C m (n + 1) 2 1 False : ℤ) = 1
        rw [C_short _ _ _ (by omega)]
        rfl)
  have trD : seriesZ (tr m (Dn m)) = d - s :=
    ser_trim
      (fun n hn => by
        change (C m (n + 2) 1 1 True : ℤ) = 1
        rw [C_short _ _ _ (by omega)]
        rfl)
  have hJ : j = d + (r - s) := by
    rw [← trR]
    ext n
    simpa [j, d, seriesZ] using j_rec m n
  have rawR :
    r = 1 + x * (r + x * (seriesZ (tr m (Dn m)) * r + seriesZ (tr m (En m)) * (e - r))) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [r, x, seriesZ, Rn, C_short (m := m) 2 2 False (Nat.zero_le m)]
    | succ
      n =>
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
        PowerSeries.coeff_succ_X_mul, map_add]
      rw [double_conv m (Dn m) (Rn m) (En m) (En m) (Rn m)]
      simpa only [r, seriesZ, PowerSeries.coeff_mk] using r_rec m n
  have rawE : e = r + x * (seriesZ (tr m (En m)) * r + seriesZ (tr m (Rn m)) * (e - r)) := by
    apply PowerSeries.ext
    intro n
    rw [map_add, double_conv m (En m) (Rn m) (Rn m) (En m) (Rn m)]
    simpa only [r, e, seriesZ, PowerSeries.coeff_mk] using e_rec m n
  have rawD : d = e + x * (seriesZ (tr m (En m)) * e + seriesZ (tr m (Rn m)) * (j - e)) := by
    apply PowerSeries.ext
    intro n
    rw [map_add, double_conv m (En m) (En m) (Rn m) (Jn m) (En m)]
    simpa only [d, e, seriesZ, PowerSeries.coeff_mk] using d_rec m n
  rw [trD, trE] at rawR
  rw [trE, trR] at rawE
  rw [trE, trR, hJ] at rawD
  change
    (r = 1 + x * r + x ^ 2 * (d - s) * r + x ^ 2 * (e - s) * (e - r)) ∧
      (e = r + x * (e - s) * r + x * (r - s) * (e - r)) ∧
        (d = e + x * (e - s) * e + x * (r - s) * (d + (r - s) - e))
  exact ⟨by linear_combination rawR, by linear_combination rawE, by linear_combination rawD⟩

private def regularPoly {A : Type*} [CommRing A] (x p r : A) : A :=
  (x - 1) * (p - 1) ^ 3 +
            (p - 1) ^ 2 *
                (p ^ 2 * x - 2 * p * x ^ 2 - p * x + p - 3 * x ^ 3 + 8 * x ^ 2 - 3 * x -
                  1) *
              r -
          x * (x - 1) * (p - 1) *
              (5 * p ^ 2 * x - 6 * p * x ^ 2 - 9 * p * x + 5 * p - 3 * x ^ 3 + 12 * x ^ 2 +
                  x -
                5) *
            r ^ 2 +
        x ^ 2 * (x - 1) ^ 2 * (p - 1) * (11 * p * x - 8 * x ^ 2 - 11 * x + 8) * r ^ 3 +
      x ^ 3 * (x - 1) ^ 3 * (-11 * p * x + 4 * x ^ 2 + 11 * x - 4) * r ^ 4 +
    4 * x ^ 5 * (x - 1) ^ 4 * r ^ 5

private theorem regular_eliminate {A : Type*} [CommRing A] (x s r e d u t : A)
    (hu : (1 - x * (r - s)) * u = 1) (ht : t = 1 + x * (e - s) * u) (he : e = r * t)
    (hd : d = r * t ^ 2 + x * (r - s) ^ 2 * u)
    (hr : r = 1 + (x + x ^ 2 * (d - s) + x ^ 3 * (e - s) ^ 2 * u) * r) :
    regularPoly x (x - x * (1 - x) * s) r = 0 := by
  let l := 1 - x * (r - s)
  let k := l - x * r
  let v := 1 - x * r
  change l * u = 1 at hu
  have ht' : l * t = l + x * (e - s) := by linear_combination l * ht + x * (e - s) * hu
  have ht'' : k * t = v := by
    dsimp [k, l, v] at *
    linear_combination ht' + x * he
  have hb : k * (e - s) = (r - s) * l := by
    dsimp [k, v, l] at *
    linear_combination (1 - x * (r - s) - x * r) * he + r * ht''
  have h0 :
    (1 - x + x ^ 2 * s) * r - 1 =
      x ^ 2 * r ^ 2 * t ^ 2 + x ^ 3 * r * ((r - s) ^ 2 + (e - s) ^ 2) * u :=
    by linear_combination hr + x ^ 2 * r * hd
  have hg :
    ((1 - x + x ^ 2 * s) * r - 1) * l * k ^ 2 =
      x ^ 2 * r ^ 2 * v ^ 2 * l + x ^ 3 * r * (r - s) ^ 2 * (k ^ 2 + l ^ 2) := by
    linear_combination
      l * k ^ 2 * h0 + x ^ 2 * r ^ 2 * l * (k * t + v) * ht'' +
          x ^ 3 * r * ((r - s) ^ 2 + (e - s) ^ 2) * k ^ 2 * hu +
        x ^ 3 * r * (k * (e - s) + (r - s) * l) * hb
  unfold regularPoly
  dsimp [k, l, v] at hg
  linear_combination -((x - 1) ^ 4) * hg

private theorem geometric_parameter {A : Type*} [CommRing A] (x : A) {m : ℕ} (hm : 2 ≤ m) :
    x - x * (1 - x) * (∑ i ∈ Finset.range (m - 1), x ^ i) = x ^ m := by
  have h := geom_sum_mul_neg x (m - 1)
  conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  linear_combination -x * h

private theorem frozen_quintic_normal_form {A : Type*} [CommRing A] (x r : A) (m : ℕ) :
    (x - 1) * (x ^ m - 1) ^ 3 +
                (x ^ m - 1) ^ 2 *
                    (x ^ (2 * m + 1) - 2 * x ^ (m + 2) - x ^ (m + 1) + x ^ m - 3 * x ^ 3 +
                          8 * x ^ 2 -
                        3 * x -
                      1) *
                  r -
              x * (x - 1) * (x ^ m - 1) *
                  (5 * x ^ (2 * m + 1) - 6 * x ^ (m + 2) - 9 * x ^ (m + 1) + 5 * x ^ m -
                          3 * x ^ 3 +
                        12 * x ^ 2 +
                      x -
                    5) *
                r ^ 2 +
            x ^ 2 * (x - 1) ^ 2 * (x ^ m - 1) *
                (11 * x ^ (m + 1) - 8 * x ^ 2 - 11 * x + 8) *
              r ^ 3 +
          x ^ 3 * (x - 1) ^ 3 * (-11 * x ^ (m + 1) + 4 * x ^ 2 + 11 * x - 4) * r ^ 4 +
        4 * x ^ 5 * (x - 1) ^ 4 * r ^ 5 =
      regularPoly x (x ^ m) r := by
  simp only [regularPoly, pow_add, two_mul, pow_one]
  ring

private theorem regular_from_boundary_cuts (r e d : PowerSeries ℤ) {m : ℕ} (hm : 2 ≤ m)
    (x := (PowerSeries.X : PowerSeries ℤ)) (hx : x = PowerSeries.X := by rfl)
    (s := ∑ i ∈ Finset.range (m - 1), x ^ i)
    (hs : s = ∑ i ∈ Finset.range (m - 1), x ^ i := by rfl)
    (hr : r = 1 + x * r + x ^ 2 * (d - s) * r + x ^ 2 * (e - s) * (e - r))
    (he : e = r + x * (e - s) * r + x * (r - s) * (e - r))
    (hd : d = e + x * (e - s) * e + x * (r - s) * (d + (r - s) - e)) :
    regularPoly x (x ^ m) r = 0 := by
  have hu' : IsUnit (1 - x * (r - s)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hx]
    simp
  obtain ⟨unit, huval⟩ := hu'
  let u : PowerSeries ℤ := ↑unit⁻¹
  have hu : (1 - x * (r - s)) * u = 1 := by rw [← huval]; exact Units.mul_inv unit
  have he' : e - r = x * (e - s) * r * u := by linear_combination u * he - (e - r) * hu
  have hd' : d - e = x * (e - s) * e * u + x * (r - s) ^ 2 * u := by
    linear_combination u * hd - (d - e) * hu
  rw [← geometric_parameter x hm, ← hs]
  apply regular_eliminate x s r e d u (1 + x * (e - s) * u) hu rfl
  · linear_combination he'
  · linear_combination hd' + (1 + x * (e - s) * u) * he'
  · linear_combination hr + x ^ 2 * (e - s) * he'

private theorem count_quintic :
    let X : PowerSeries ℤ := PowerSeries.X
    let R : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => (linearStackCount m n : ℤ)
    ∀ m,
      2 ≤ m →
        (X - 1) * (X ^ m - 1) ^ 3 +
                    (X ^ m - 1) ^ 2 *
                        (X ^ (2 * m + 1) - 2 * X ^ (m + 2) - X ^ (m + 1) + X ^ m -
                                3 * X ^ 3 +
                              8 * X ^ 2 -
                            3 * X -
                          1) *
                      R m -
                  X * (X - 1) * (X ^ m - 1) *
                      (5 * X ^ (2 * m + 1) - 6 * X ^ (m + 2) - 9 * X ^ (m + 1) + 5 * X ^ m -
                              3 * X ^ 3 +
                            12 * X ^ 2 +
                          X -
                        5) *
                    R m ^ 2 +
                X ^ 2 * (X - 1) ^ 2 * (X ^ m - 1) *
                    (11 * X ^ (m + 1) - 8 * X ^ 2 - 11 * X + 8) *
                  R m ^ 3 +
              X ^ 3 * (X - 1) ^ 3 * (-11 * X ^ (m + 1) + 4 * X ^ 2 + 11 * X - 4) * R m ^ 4 +
            4 * X ^ 5 * (X - 1) ^ 4 * R m ^ 5 =
          0 := by
  dsimp only
  intro m hm
  have heq : (PowerSeries.mk fun n => (linearStackCount m n : ℤ)) = seriesZ (Rn m) := by
    ext n
    simpa only [seriesZ, PowerSeries.coeff_mk] using (Rn_provider m n).symm
  rw [heq, frozen_quintic_normal_form]
  obtain ⟨hr, he, hd⟩ := boundary_series m hm
  exact
    regular_from_boundary_cuts (seriesZ (Rn m)) (seriesZ (En m)) (seriesZ (Dn m)) hm (hr :=
      hr) (he := he) (hd := hd)

end Regular

-- Lengthening every right endpoint is an inverse to reduction on the specified diagram
-- classes.
namespace Reduction

open ArcDiagram Finset

private abbrev Diagram :=
  Finset (ℕ × ℕ)

private def liftArc (k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (a.1, a.2 + k)

private theorem liftArc_injective (k : ℕ) : Function.Injective (liftArc k) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simpa [liftArc] using h

private def liftDiagram (k : ℕ) (D : Diagram) : Diagram :=
  D.image (liftArc k)

private theorem lift_rdeg (k : ℕ) (D : Diagram) (v : ℕ) :
    rdeg (liftDiagram k D) v = rdeg D v := by
  unfold rdeg liftDiagram
  rw [filter_image, card_image_of_injective _ (liftArc_injective k)]
  rfl

private theorem lift_ldeg (k : ℕ) (D : Diagram) (v : ℕ) :
    ldeg (liftDiagram k D) (v + k) = ldeg D v := by
  simp [ldeg, liftDiagram, filter_image, card_image_of_injective _ (liftArc_injective k),
    liftArc]

private theorem ldeg_pos_iff (D : Diagram) (v : ℕ) : 0 < ldeg D v ↔ ∃ a ∈ D, a.2 = v := by
  rw [ldeg, card_pos, filter_nonempty_iff]

private theorem rdeg_pos_iff (D : Diagram) (v : ℕ) : 0 < rdeg D v ↔ ∃ a ∈ D, a.1 = v := by
  rw [rdeg, card_pos, filter_nonempty_iff]

private abbrev Good (n : ℕ) (D : Diagram) :=
  ∀ a ∈ D, 1 ≤ a.1 ∧ a.1 < a.2 ∧ a.2 ≤ n

private theorem separated_of_lift {k n : ℕ} {D : Diagram} (h : Good n D)
    (hn : IsStack (n + k) (liftDiagram k D)) {i j : ℕ} (hle : i ≤ j) (hl : 0 < ldeg D i)
    (hr : 0 < rdeg D j) : i + k ≤ j := by
  obtain ⟨a, ha, rfl⟩ := (ldeg_pos_iff D i).mp hl
  obtain ⟨b, hb, rfl⟩ := (rdeg_pos_iff D j).mp hr
  have ha' : liftArc k a ∈ liftDiagram k D := mem_image_of_mem _ ha
  have hb' : liftArc k b ∈ liftDiagram k D := mem_image_of_mem _ hb
  have hab := hn.2 _ ha' _ hb'
  simp only [liftArc] at hab
  have := h a ha
  have := h b hb
  omega

private theorem reduced_of_lift {k n : ℕ} {D : Diagram} (hk : 0 < k) (h : Good n D)
    (hs : IsStack (n + k) (liftDiagram k D)) (hd : IsLinear (n + k) (liftDiagram k D)) :
    IsReducedZigzagStack (k + 1) n D := by
  have sep := fun {i j} (hij : i ≤ j) (hl : 0 < ldeg D i) (hr : 0 < rdeg D j) =>
    separated_of_lift h hs hij hl hr
  refine ⟨⟨⟨h, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    apply hs.2 (liftArc k a) (mem_image_of_mem _ ha) (liftArc k b) (mem_image_of_mem _ hb)
    change a.1 < b.1 ∧ b.1 < a.2 + k ∧ a.2 + k < b.2 + k
    omega
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
    have h₁ := hd v (mem_Icc.mpr ⟨hv₁, by omega⟩)
    have h₂ := hd (v + k) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [lift_rdeg] at h₁
    rw [lift_ldeg] at h₂
    by_cases hl : 0 < ldeg D v
    · have hr : rdeg D v = 0 := by
        by_contra! hp
        have := sep (le_refl v) hl (by omega : 0 < rdeg D v)
        omega
      omega
    · omega
  · intro i hi
    obtain ⟨ha, hb⟩ := mem_Icc.mp hi
    have hd' := hd (i + k) (mem_Icc.mpr ⟨by omega, by omega⟩)
    simpa [lift_ldeg, lift_rdeg, Nat.add_assoc] using hd'
  · intro i _ j _ hij hl hr
    have := sep hij.le hl hr
    omega

private theorem stack_lift_of_reduced {k n : ℕ} {D : Diagram}
    (h : IsReducedZigzagStack (k + 1) n D) : IsStack (n + k) (liftDiagram k D) := by
  obtain ⟨⟨⟨hD, hNC⟩, hZ⟩, _, hSep⟩ := h
  constructor
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have := hD _ ha
    simp only [liftArc]
    omega
  · intro z hz w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
    change ¬(a.1 < b.1 ∧ b.1 < a.2 + k ∧ a.2 + k < b.2 + k)
    intro hc
    have hna := hD _ ha
    have hnb := hD _ hb
    have hnc := hNC _ ha _ hb
    have hl := (ldeg_pos_iff D a.2).mpr ⟨_, ha, rfl⟩
    have hr := (rdeg_pos_iff D b.1).mpr ⟨_, hb, rfl⟩
    by_cases he : a.2 = b.1
    · rw [← he] at hr
      have := hZ a.2 (mem_Icc.mpr ⟨by omega, hna.2.2⟩)
      omega
    · have hh :=
        hSep a.2 (mem_Icc.mpr ⟨by omega, hna.2.2⟩) b.1 (mem_Icc.mpr ⟨hnb.1, by omega⟩)
          (by omega) hl hr
      omega

private theorem linear_lift_of_reduced {k n : ℕ} {D : Diagram}
    (h : IsReducedZigzagStack (k + 1) n D) : IsLinear (n + k) (liftDiagram k D) := by
  intro v _
  rw [lift_rdeg]
  obtain ⟨⟨hs, hZ⟩, hSum, _⟩ := h
  have hr_bound (hp : 0 < rdeg D v) : v ∈ Icc 1 n := by
    obtain ⟨a, ha, rfl⟩ := (rdeg_pos_iff D v).mp hp
    have := hs.1 _ ha
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hl : 0 < ldeg (liftDiagram k D) v
  · obtain ⟨z, hz, eq⟩ := (ldeg_pos_iff _ v).mp hl
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    change a.2 + k = v at eq
    subst v
    rw [lift_ldeg]
    have hD := hs.1 _ ha
    by_cases hr : 0 < rdeg D (a.2 + k)
    · have hR := mem_Icc.mp (hr_bound hr)
      have ht := hSum a.2 (mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa [Nat.add_assoc] using ht
    · have := (hZ a.2 (mem_Icc.mpr ⟨by omega, hD.2.2⟩)).1
      omega
  · by_cases hr : 0 < rdeg D v
    · have := (hZ v (hr_bound hr)).1
      omega
    · omega

private theorem reduce_lift (k : ℕ) (D : Diagram) : reduce (k + 1) (liftDiagram k D) = D := by
  ext ⟨i, j⟩
  simp [reduce, liftDiagram, liftArc]

private theorem lift_reduce {n k : ℕ} {D : Diagram} (hs : IsStack (n + k) D)
    (hR : IsMRegular (k + 1) D) : liftDiagram k (reduce (k + 1) D) = D := by
  ext b
  constructor
  · intro hb
    obtain ⟨_, hd, rfl⟩ := mem_image.mp hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    have := hs.1 a ha
    have := hR a ha
    have he : a.2 - k + k = a.2 := by omega
    simpa [liftArc, he] using ha
  · intro hb
    refine mem_image.mpr ⟨_, mem_image_of_mem _ hb, ?_⟩
    have := hs.1 b hb
    have := hR b hb
    have he : b.2 - k + k = b.2 := by omega
    simp [liftArc, he]

private theorem reduction_bij (m n : ℕ) (hm : 2 ≤ m) :
    Set.BijOn (reduce m)
      {D | IsStack (n + m - 1) D ∧ IsMRegular m D ∧ IsLinear (n + m - 1) D}
      {D | IsReducedZigzagStack m n D} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [show n + (k + 1) - 1 = n + k by omega]
  refine ⟨?_, ?_, ?_⟩
  · rintro D ⟨hs, hR, hd⟩
    have hinv := lift_reduce hs hR
    refine reduced_of_lift (by omega) ?_ (by rw [hinv]; exact hs) (by rw [hinv]; exact hd)
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    have := hs.1 _ hb
    have := hR _ hb
    change 1 ≤ b.1 ∧ b.1 < b.2 - (k.succ - 1) ∧ b.2 - (k.succ - 1) ≤ n
    omega
  · rintro D ⟨hs, hR, _⟩ E ⟨ht, hS, _⟩ he
    simpa [lift_reduce hs hR, lift_reduce ht hS] using congrArg (liftDiagram k) he
  · intro D hD
    refine
      ⟨liftDiagram k D, ⟨stack_lift_of_reduced hD, ?_, linear_lift_of_reduced hD⟩,
        reduce_lift k D⟩
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have := hD.1.1.1 a ha
    simp only [liftArc]
    omega

private theorem reduced_count (m n : ℕ) (hm : 2 ≤ m) :
    reducedZigzagStackCount m n = linearStackCount m (n + m - 1) := by
  let s :=
    (diagrams (n + m - 1)).filter fun D =>
      IsStack (n + m - 1) D ∧ IsMRegular m D ∧ IsLinear (n + m - 1) D
  let t := (diagrams n).filter (IsReducedZigzagStack m n)
  have hs :
    (s : Set Diagram) =
      {D | IsStack (n + m - 1) D ∧ IsMRegular m D ∧ IsLinear (n + m - 1) D} := by
    ext D
    exact
      ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨ArcCuts.mem_diagrams h.1, h⟩⟩
  have ht : (t : Set Diagram) = {D | IsReducedZigzagStack m n D} := by
    ext D
    exact
      ⟨fun h => (mem_filter.mp h).2, fun h =>
        mem_filter.mpr ⟨ArcCuts.mem_diagrams h.1.1, h⟩⟩
  have hb := reduction_bij m n hm
  rw [← hs, ← ht] at hb
  exact (Finset.card_nbij (s := s) (t := t) (reduce m) hb.1 hb.2.1 hb.2.2).symm

private theorem linear_count_short {m n : ℕ} (hn : n ≤ m) : linearStackCount m n = 1 := by
  unfold linearStackCount
  suffices h :
    (diagrams n).filter (fun D => IsStack n D ∧ IsMRegular m D ∧ IsLinear n D) = {∅} by
    simp [h]
  ext D
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨_, hs, hreg, _⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have := hs.1 _ ha
    have := hreg _ ha
    omega
  · rintro rfl
    simp [diagrams, IsStack, IsMRegular, IsLinear, ldeg, rdeg]

private theorem reduction_series (m : ℕ) (hm : 2 ≤ m) :
    (PowerSeries.mk fun n => (linearStackCount m n : ℤ)) =
      ∑ i ∈ range (m - 1), PowerSeries.X ^ i +
        PowerSeries.X ^ (m - 1) *
          (PowerSeries.mk fun n => (reducedZigzagStackCount m n : ℤ)) := by
  apply PowerSeries.ext
  intro d
  simp only [map_add, map_sum, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]
  by_cases hd : m - 1 ≤ d
  · have he : d - (m - 1) + m - 1 = d := by omega
    simp [hd, sum_ite_eq, reduced_count m (d - (m - 1)) hm, he, Nat.not_lt.mpr hd]
  · simp [hd, sum_ite_eq, Nat.lt_of_not_ge hd,
      linear_count_short (m := m) (n := d) (by omega)]

end Reduction

-- Bound finite partial sums by a nonnegative supersolution before asserting convergence of the
-- counted series.
namespace Majorant

open Finset PowerSeries
private abbrev PS :=
  PowerSeries ℤ
private noncomputable def term (p : PS) (r : ℝ) (n : ℕ) : ℝ :=
  ((coeff n p : ℤ) : ℝ) * r ^ n

private structure Bounds (p : PS) (r : ℝ) (N : ℕ) (v : ℝ) : Prop where
  nonneg : ∀ n < N, 0 ≤ term p r n
  le : ∑ n ∈ range N, term p r n ≤ v

private theorem term_product (p q : PS) (r : ℝ) (n : ℕ) :
    term (p * q) r n = ∑ i ∈ range (n + 1), term p r i * term q r (n - i) := by
  unfold term
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have he : i + (n - i) = n := by have := mem_range.mp hi; omega
  have hpow : r ^ n = r ^ i * r ^ (n - i) := by rw [← pow_add, he]
  rw [hpow]
  ring

private theorem Bounds.prod {p q : PS} {r a b : ℝ} {N : ℕ} (hp : Bounds p r N a)
    (hq : Bounds q r N b) : Bounds (p * q) r N (a * b) := by
  have hn₁ := sum_nonneg (s := range N) (fun i h => hp.nonneg i (mem_range.mp h))
  have hn₂ := sum_nonneg (s := range N) (fun i h => hq.nonneg i (mem_range.mp h))
  constructor
  · intro n hn
    rw [term_product]
    apply sum_nonneg
    intro i hi
    have := mem_range.mp hi
    exact mul_nonneg (hp.nonneg _ (by omega)) (hq.nonneg _ (by omega))
  · simp_rw [term_product]
    rw [sum_range_diag_flip N (fun i j => term p r i * term q r j)]
    apply le_trans _ (mul_le_mul hp.le hq.le hn₂ (hn₁.trans hp.le))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hp.nonneg _ (mem_range.mp hi))
    exact
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..))
        (fun j hj _ => hq.nonneg j (mem_range.mp hj))

private theorem Bounds.plus {p q : PS} {r a b : ℝ} {N : ℕ} (hp : Bounds p r N a)
    (hq : Bounds q r N b) : Bounds (p + q) r N (a + b) := by
  have he (n : ℕ) : term (p + q) r n = term p r n + term q r n := by simp [term, add_mul]
  constructor
  · exact fun n h => he n ▸ add_nonneg (hp.nonneg n h) (hq.nonneg n h)
  · simp_rw [he, sum_add_distrib]
    exact add_le_add hp.le hq.le

private theorem nat_bound (c N : ℕ) (r : ℝ) : Bounds (c : PS) r N c := by
  have he (n : ℕ) : term (c : PS) r n = if n = 0 then (c : ℝ) else 0 := by
    change (((coeff n (C (c : ℤ)) : ℤ) : ℝ) * r ^ n) = _
    rw [PowerSeries.coeff_C]
    by_cases hn : n = 0 <;> simp [hn]
  constructor
  · intro n _; rw [he]; split <;> positivity
  · simp_rw [he]
    simp only [sum_ite_eq', mem_range]
    split_ifs <;>
      first
      | exact le_rfl
      | positivity

private theorem x_bound (r : ℝ) (hr : 0 ≤ r) (N : ℕ) : Bounds X r N r := by
  have he (n : ℕ) : term X r n = if n = 1 then r else 0 := by
    by_cases hn : n = 1 <;> simp [term, PowerSeries.coeff_X, hn]
  constructor
  · intro n _; rw [he]; split <;> positivity
  · simp_rw [he]; simp only [sum_ite_eq', mem_range]
    split_ifs <;>
      first
      | exact le_rfl
      | positivity

private theorem shifted_bound {p : PS} {r c : ℝ} {N : ℕ} (hr : 0 ≤ r)
    (hp : Bounds p r N c) : Bounds (X * p) r (N + 1) (r * c) := by
  have h0 : term (X * p) r 0 = 0 := by simp [term]
  have h1 (n : ℕ) : term (X * p) r (n + 1) = r * term p r n := by
    simp [term, pow_succ]
    ring
  constructor
  · intro n hn
    cases n with
    | zero => exact h0.ge
    | succ n => rw [h1]; exact mul_nonneg hr (hp.nonneg n (by omega))
  · rw [sum_range_succ', h0, add_zero]
    simp_rw [h1]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hp.le hr

private theorem eval_bound {ι : Type*} (p : MvPolynomial ι ℕ) {values : ι → PS} {r : ℝ}
    {b : ι → ℝ} {N : ℕ} (h : ∀ i, Bounds (values i) r N (b i)) :
    Bounds (MvPolynomial.eval₂ (Nat.castRingHom PS) values p) r N
      (MvPolynomial.eval₂ (Nat.castRingHom ℝ) b p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using nat_bound a N r
  | add p q ih jh => simpa using ih.plus jh
  | mul_X p i ih => simpa using ih.prod (h i)

private theorem bounded_system {ι : Type*} (P : ι → MvPolynomial (Option ι) ℕ) (y : ι → PS)
    (eqn :
      ∀ i, y i = X * MvPolynomial.eval₂ (Nat.castRingHom PS) (fun t => t.elim X y) (P i))
    {r : ℝ} (hr : 0 ≤ r) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (supersol :
      ∀ i, r * MvPolynomial.eval₂ (Nat.castRingHom ℝ) (fun t => t.elim r v) (P i) ≤ v i) :
    ∀ i, (∀ n, 0 ≤ term (y i) r n) ∧ Summable (term (y i) r) ∧ ∑' n, term (y i) r n ≤ v i := by
  have H (N : ℕ) : ∀ i, Bounds (y i) r N (v i) := by
    induction N with
    | zero => intro i; exact ⟨by simp, by simpa using hv i⟩
    | succ N ih =>
      intro i
      have hvars (j : Option ι) : Bounds (j.elim X y) r N (j.elim r v) := by
        cases j with
        | none => exact x_bound r hr N
        | some j => exact ih j
      have h := shifted_bound hr (eval_bound (P i) hvars)
      rw [← eqn i] at h
      exact ⟨h.nonneg, h.le.trans (supersol i)⟩
  intro i
  have hn (n : ℕ) := (H (n + 1) i).nonneg n (by omega)
  have hs := summable_of_sum_range_le hn (fun n => (H n i).le)
  exact ⟨hn, hs, hs.tsum_le_of_sum_range_le (fun n => (H n i).le)⟩

end Majorant

-- Two consecutive nonzero coefficients force strict inequality in the triangle inequality away
-- from the positive point of a convergence circle.
namespace StrictSum

open Filter Complex
open scoped Topology

private theorem pair_strict (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {w : ℂ} (hw : ‖w‖ = 1)
    (hn : w ≠ 1) : ‖(a : ℂ) + (b : ℂ) * w‖ < a + b := by
  have ha' : ‖(a : ℂ)‖ = a := by simp [Real.norm_eq_abs, abs_of_pos ha]
  have hb' : ‖(b : ℂ) * w‖ = b := by simp [hw, Real.norm_eq_abs, abs_of_pos hb]
  conv_rhs => rw [← ha', ← hb']
  apply (norm_add_le _ _).lt_of_ne
  intro h
  have hh := norm_add_eq_iff_real.mp h
  rw [ha', hb'] at hh
  change (b : ℂ) * a = (a : ℂ) * (b * w) at hh
  apply hn
  have heq : (a : ℂ) * b * w = (a : ℂ) * b * 1 := by linear_combination -hh
  exact mul_left_cancel₀ (by exact_mod_cast mul_ne_zero ha.ne' hb.ne') heq

private theorem aperiodic_sum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (h₀ : 0 < a 0) (h₁ : 0 < a 1) {w : ℂ} (hw : ‖w‖ = 1) (hn : w ≠ 1) :
    ‖∑' n : ℕ, (a n : ℂ) * w ^ n‖ < ∑' n, a n := by
  let f := fun n : ℕ => (a n : ℂ) * w ^ n
  have hnorm (n : ℕ) : ‖f n‖ = a n := by
    simp [f, hw, Real.norm_eq_abs, abs_of_nonneg (ha n)]
  have hns : Summable (fun n => ‖f n‖) := (funext hnorm).symm ▸ hs
  have hf : Summable f := hns.of_norm
  change ‖∑' n, f n‖ < _
  rw [← hf.sum_add_tsum_nat_add 2, ← hs.sum_add_tsum_nat_add 2]
  have htail : ‖∑' n, f (n + 2)‖ ≤ ∑' n, a (n + 2) := by
    have hns' : Summable (fun n : ℕ => ‖f (n + 2)‖) :=
      (summable_nat_add_iff (f := fun n => ‖f n‖) 2).mpr hns
    simpa only [hnorm] using norm_tsum_le_tsum_norm hns'
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ?_ htail)
  simpa [f, Finset.sum_range_succ] using pair_strict _ _ h₀ h₁ hw hn

end StrictSum

-- Subtract the singular terms of orders one half and three halves. The remaining second
-- derivative is bounded, so a Cauchy estimate suffices.
namespace Transfer

open Complex (wimanTaylorCoefficient)
open Filter Asymptotics Real
open scoped Topology

private noncomputable def rootCoeff (n : ℕ) : ℝ :=
  -((-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n)

private theorem rootCoeff_rec (n : ℕ) :
    ((n : ℝ) + 1) * rootCoeff (n + 1) = ((n : ℝ) - 1 / 2) * rootCoeff n := by
  have h := Ring.choose_smul_choose (1 / 2 : ℝ) (n := n + 1) (k := n) (by omega)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  unfold rootCoeff
  rw [pow_succ]
  linear_combination (-1 : ℝ) ^ n * h

private theorem rootCoeff_exact (n : ℕ) :
    rootCoeff n * (4 ^ n * (2 * (n : ℝ) - 1)) = Nat.centralBinom n := by
  induction n with
  | zero => norm_num [rootCoeff, Ring.choose_zero_right]
  | succ n
    ih =>
    have hc :
      ((n : ℝ) + 1) * Nat.centralBinom (n + 1) =
        2 * (2 * (n : ℝ) + 1) * Nat.centralBinom n :=
      by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    rw [Nat.cast_succ, pow_succ]
    linear_combination
      (4 ^ n * 4 * (2 * ((n : ℝ) + 1) - 1)) * (rootCoeff_rec n) +
          2 * (2 * (n : ℝ) + 1) * ih -
        hc

private noncomputable def mass (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / 4 ^ n * √(n : ℝ)

private theorem mass_sq (n : ℕ) :
    (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) / π ≤ mass n ^ 2 ∧
      mass n ^ 2 ≤ (4 * (n : ℝ)) / (4 * (n : ℝ) + 1) / π := by
  obtain ⟨hl, hu⟩ := Nat.two_mul_sixteen_pow_lt_centralBinom_sq_mul_pi_and_lt n
  have h4 : (4 ^ n : ℝ) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have he : mass n ^ 2 = (Nat.centralBinom n : ℝ) ^ 2 * n / 16 ^ n := by
    unfold mass
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), h4]
    ring
  rw [he]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)]

private theorem fraction_tendsto (k : ℝ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => k * n / (k * n + 1) / π) atTop (𝓝 (1 / π)) := by
  have hden : Tendsto (fun n : ℕ => k * n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hk)
  have hz : Tendsto (fun n : ℕ => 1 / (k * n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).div_const π
  simpa only [sub_zero] using
    h.congr
      (fun n => by
        have hne : k * (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring)

private theorem mass_tendsto : Tendsto mass atTop (𝓝 (1 / √π)) := by
  have h :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (fraction_tendsto 2 (by norm_num))
      (fraction_tendsto 4 (by norm_num)) (fun n => (mass_sq n).1) (fun n => (mass_sq n).2)
  have hm (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity
  rw [← show √(1 / π) = 1 / √π by simp [one_div, Real.sqrt_inv]]
  exact h.sqrt.congr (fun n => Real.sqrt_sq (hm n))

private theorem root_scaled_limit :
    Tendsto (fun n : ℕ => rootCoeff n * (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (1 / (2 * √π))) := by
  have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hzero : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h := mass_tendsto.mul (((tendsto_const_nhds (x := (1 : ℝ))).add hzero).div_const 2)
  rw [show 1 / √π * ((1 + 0) / 2) = 1 / (2 * √π) by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have ht : (1 + 1 / (2 * (n : ℝ) - 1)) / 2 = n / (2 * (n : ℝ) - 1) := by field_simp; ring
  change mass n * ((1 + 1 / (2 * (n : ℝ) - 1)) / 2) = _
  rw [ht, mass, ← rootCoeff_exact n, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp

private noncomputable def rootFun (z : ℂ) : ℂ :=
  (1 - z) ^ (1 / 2 : ℂ)

private theorem coeff_scalars {f : ℂ → ℂ} {q : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (.ofScalars ℂ q) 0) (n : ℕ) : wimanTaylorCoefficient f n = q n := by
  have h := hf.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hf
  simpa [wimanTaylorCoefficient] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h

private theorem root_coeff (n : ℕ) : wimanTaylorCoefficient rootFun n = -(rootCoeff n : ℂ) := by
  let d := -(ContinuousLinearMap.id ℂ ℂ)
  have h0 :
    HasFPowerSeriesAt (fun z : ℂ => (1 + z) ^ (1 / 2 : ℂ)) (binomialSeries ℂ (1 / 2 : ℂ))
      (d 0) :=
    by simpa [d] using Complex.one_add_cpow_hasFPowerSeriesAt_zero
  have hh := h0.compContinuousLinearMap (u := d) (x := (0 : ℂ))
  have hp :
    HasFPowerSeriesAt rootFun
      (.ofScalars ℂ (fun k => (-1 : ℂ) ^ k * Ring.choose (1 / 2 : ℂ) k)) 0 := by
    change HasFPowerSeriesAt (fun z : ℂ => (1 - z) ^ (1 / 2 : ℂ)) _ 0
    simpa [d, Function.comp_def, sub_eq_add_neg, binomialSeries,
      FormalMultilinearSeries.ofScalars_comp_neg_id] using hh
  rw [coeff_scalars hp]
  simp [rootCoeff, Complex.ofReal_choose]

private theorem residual_bound (f : ℂ → ℂ) (M : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv (deriv f) z‖ ≤ M) (n : ℕ) :
    ‖wimanTaylorCoefficient f (n + 2)‖ ≤ M / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hd : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := fun z hz =>
    (hf z hz).deriv.deriv.differentiableAt.differentiableWithinAt
  have hC {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖iteratedDeriv n (deriv (deriv f)) 0‖ * t ^ n ≤ n.factorial * M := by
    apply (le_div_iff₀ (pow_pos ht n)).mp
    apply
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ht
        (hd.diffContOnCl_ball (Metric.closedBall_subset_ball ht'))
    intro z hz
    exact hb z (Metric.closedBall_subset_ball ht' (Metric.sphere_subset_closedBall hz))
  have ht :
    Tendsto (fun t : ℝ => ‖iteratedDeriv n (deriv (deriv f)) 0‖ * t ^ n) (𝓝[<] (1 : ℝ))
      (𝓝 (‖iteratedDeriv n (deriv (deriv f)) 0‖ * (1 : ℝ) ^ n)) :=
    tendsto_const_nhds.mul
      ((continuous_id.pow n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h :=
    le_of_tendsto (b := (n.factorial : ℝ) * M) ht
      (by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact hC ht.1 ht.2)
  simp only [one_pow, mul_one] at h
  unfold wimanTaylorCoefficient
  rw [norm_div, Complex.norm_natCast, iteratedDeriv_succ', iteratedDeriv_succ']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h' :=
    mul_le_mul_of_nonneg_right h
      (show (0 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) by positivity)
  linarith only [h']

private theorem pow_coeff (a : ℝ) (n : ℕ) :
    wimanTaylorCoefficient (fun z : ℂ => (1 - z) ^ (a : ℂ)) n =
      ((-1 : ℂ) ^ n) * (Ring.choose a n : ℝ) := by
  let d := -(ContinuousLinearMap.id ℂ ℂ)
  have h0 :
    HasFPowerSeriesAt (fun z : ℂ => (1 + z) ^ (a : ℂ)) (binomialSeries ℂ (a : ℂ)) (d 0) :=
    by simpa [d] using Complex.one_add_cpow_hasFPowerSeriesAt_zero
  have hh := h0.compContinuousLinearMap (u := d) (x := (0 : ℂ))
  have hp :
    HasFPowerSeriesAt (fun z : ℂ => (1 - z) ^ (a : ℂ))
      (.ofScalars ℂ (fun k => (-1 : ℂ) ^ k * Ring.choose (a : ℂ) k)) 0 := by
    simpa [d, Function.comp_def, sub_eq_add_neg, binomialSeries,
      FormalMultilinearSeries.ofScalars_comp_neg_id] using hh
  simpa only [Complex.ofReal_choose] using coeff_scalars hp n

private theorem root_cube_coeff (n : ℕ) :
    wimanTaylorCoefficient (fun z => rootFun z ^ 3) n =
      ((3 * rootCoeff n / (2 * (n : ℝ) - 3) : ℝ) : ℂ) := by
  have he (z : ℂ) : rootFun z ^ 3 = (1 - z) ^ ((3 / 2 : ℝ) : ℂ) := by
    rw [rootFun, ← Complex.cpow_nat_mul]
    norm_num
  simp_rw [he]
  rw [pow_coeff]
  have hx :
    (-1 : ℝ) ^ n * Ring.choose (3 / 2 : ℝ) n = 3 * rootCoeff n / (2 * (n : ℝ) - 3) := by
    cases n with
    | zero => norm_num [rootCoeff, Ring.choose_zero_right]
    | succ
      n =>
      have hN : 2 * ((n : ℝ) + 1) - 3 ≠ 0 := by
        cases n with
        | zero => norm_num
        | succ k => push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [Nat.cast_succ, eq_div_iff hN]
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Ring.choose_succ_succ, pow_succ,
        mul_add]
      have h := rootCoeff_rec n
      unfold rootCoeff at h ⊢
      rw [pow_succ] at h ⊢
      linear_combination -2 * h
  exact_mod_cast hx

private theorem root_cube_scaled :
    Tendsto (fun n : ℕ =>
      wimanTaylorCoefficient (fun z => rootFun z ^ 3) n * ((n : ℝ) ^ (3 / 2 : ℝ) : ℝ))
      atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) - 3) atTop atTop :=
    tendsto_atTop_add_const_right _ (-3)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hh := ((tendsto_const_nhds (x := (3 : ℝ))).mul root_scaled_limit).div_atTop hden
  have hc :
    Tendsto
      (fun n : ℕ =>
        ((3 * (rootCoeff n * (n : ℝ) ^ (3 / 2 : ℝ)) / (2 * (n : ℝ) - 3) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  apply hc.congr'
  filter_upwards [] with n
  rw [root_cube_coeff]
  push_cast
  ring

private theorem root_sq (z : ℂ) : rootFun z ^ 2 = 1 - z := by
  rw [rootFun, ← Complex.cpow_nat_mul]
  norm_num

private theorem root_zero_iff (z : ℂ) : rootFun z = 0 ↔ z = 1 := by
  constructor
  · intro hz
    have := root_sq z
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at this
    linear_combination this
  · rintro rfl
    simp [rootFun]

private theorem root_cont_one : Tendsto rootFun (𝓝 1) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 0) := by
    simpa only [Pi.sub_def, id_eq, sub_self] using
      (continuous_const.sub continuous_id : Continuous (fun z : ℂ => 1 - z)).tendsto 1
  have e := (Complex.continuousAt_sqrt (z := 0) (Or.inl (by simp))).tendsto.comp h
  unfold rootFun
  simpa [Complex.sqrt, one_div, Function.comp_def] using e

private theorem root_chart_analytic {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    AnalyticAt ℂ rootFun z := by
  apply AnalyticAt.cpow (analyticAt_const.sub analyticAt_id) analyticAt_const hz

private theorem root_derivative {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt rootFun (-(2 * rootFun z)⁻¹) z := by
  have hn : rootFun z ≠ 0 := by
    intro he
    obtain rfl := (root_zero_iff z).mp he
    simp at hz
  have h := (root_chart_analytic hz).differentiableAt.hasDerivAt
  have hh : HasDerivAt (fun v : ℂ => 1 - v) (2 * rootFun z * deriv rootFun z) z := by
    have he : (fun v => rootFun v ^ 2) = fun v : ℂ => 1 - v := funext root_sq
    rw [← he]
    simpa using h.fun_pow 2
  have eq := hh.unique ((hasDerivAt_id z).const_sub 1)
  apply h.congr_deriv
  field_simp
  linear_combination eq

private theorem five_terms {H : ℂ → ℂ} (hh : AnalyticAt ℂ H 0) :
    ∃ (a b c d : ℂ) (V : ℂ → ℂ),
      AnalyticAt ℂ V 0 ∧
        ∀ u : ℂ,
          H u = a + deriv H 0 * u + b * u ^ 2 + c * u ^ 3 + d * u ^ 4 + u ^ 5 * V u := by
  let H₁ := dslope H 0
  let H₂ := dslope H₁ 0
  let H₃ := dslope H₂ 0
  let H₄ := dslope H₃ 0
  let H₅ := dslope H₄ 0
  have eqv (f : ℂ → ℂ) (u : ℂ) : u * dslope f 0 u = f u - f 0 := by
    simpa using sub_smul_dslope f 0 u
  have h₅ : AnalyticAt ℂ H₅ 0 := (((((hh.dslope 0).dslope 0).dslope 0).dslope 0).dslope 0)
  refine ⟨H 0, H₂ 0, H₃ 0, H₄ 0, H₅, h₅, ?_⟩
  intro u
  have h₀ : u * H₁ u = H u - H 0 := eqv ..
  have h₁ : u * H₂ u = H₁ u - deriv H 0 := by simpa [H₁] using eqv H₁ u
  have h₂ : u * H₃ u = H₂ u - H₂ 0 := eqv ..
  have h₃ : u * H₄ u = H₃ u - H₃ 0 := eqv ..
  have h₄ : u * H₅ u = H₄ u - H₄ 0 := eqv ..
  linear_combination -h₀ - u * h₁ - u ^ 2 * h₂ - u ^ 3 * h₃ - u ^ 4 * h₄

private noncomputable def model (a b d : ℂ) (V : ℂ → ℂ) (u : ℂ) :=
  a + b * u ^ 2 + d * u ^ 4 + u ^ 5 * V u
private noncomputable def modelD (b d : ℂ) (V : ℂ → ℂ) (u : ℂ) :=
  -b - 2 * d * u ^ 2 - (5 * u ^ 3 * V u + u ^ 4 * deriv V u) / 2
private noncomputable def modelDD (d : ℂ) (V : ℂ → ℂ) (u : ℂ) :=
  2 * d + (15 * u * V u + 9 * u ^ 2 * deriv V u + u ^ 3 * deriv (deriv V) u) / 4

private theorem model_derivs (a b d : ℂ) {V : ℂ → ℂ} {u : ℂ} (hu : AnalyticAt ℂ V u) :
    HasDerivAt (model a b d V) (-2 * u * modelD b d V u) u ∧
      HasDerivAt (modelD b d V) (-2 * u * modelDD d V u) u := by
  have hv := hu.differentiableAt
  have hv' := hu.deriv.differentiableAt
  constructor
  · have h : DifferentiableAt ℂ (model a b d V) u := by unfold model; fun_prop
    apply h.hasDerivAt.congr_deriv
    unfold model modelD
    simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add]
    ring
  · have h : DifferentiableAt ℂ (modelD b d V) u := by unfold modelD; fun_prop
    apply h.hasDerivAt.congr_deriv
    unfold modelD modelDD
    simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_sub, deriv_fun_add,
      div_eq_mul_inv]
    ring

private theorem slit_open : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z : ℂ => 1 - z))

private theorem compose_root_deriv {A B : ℂ → ℂ} {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (h : HasDerivAt A (-2 * rootFun z * B (rootFun z)) (rootFun z)) :
    deriv (fun z => A (rootFun z)) z = B (rootFun z) := by
  have hn : rootFun z ≠ 0 := by intro he; obtain rfl := (root_zero_iff z).mp he; simp at hz
  calc
    deriv (fun z => A (rootFun z)) z =
        (-2 * rootFun z * B (rootFun z)) * (-(2 * rootFun z)⁻¹) :=
      (h.comp z (root_derivative hz)).deriv
    _ = _ := by field_simp

private theorem model_second_deriv (a b d : ℂ) {V : ℂ → ℂ} {z : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) (hv : AnalyticAt ℂ V (rootFun z)) :
    deriv (deriv (fun z => model a b d V (rootFun z))) z = modelDD d V (rootFun z) := by
  have he :
    deriv (fun z => model a b d V (rootFun z)) =ᶠ[𝓝 z] fun z => modelD b d V (rootFun z) := by
    filter_upwards [slit_open.mem_nhds hz,
      (root_chart_analytic hz).continuousAt.tendsto.eventually
        hv.eventually_analyticAt] with
      w hw hvw
    exact compose_root_deriv hw (model_derivs a b d hvw).1
  exact he.deriv_eq.trans (compose_root_deriv hz (model_derivs a b d hv).2)

private theorem closed_disk_slit {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1)
    (hne : z ≠ 1) : 1 - z ∈ Complex.slitPlane := by
  have hnorm : ‖z‖ ≤ 1 := by simpa using hz
  have hr := z.re_le_norm
  left
  change 0 < (1 : ℝ) - z.re
  by_contra! h
  have h₁ : z.re = 1 := by linarith
  have hin : z.im = 0 := by
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply, h₁] at hn
    nlinarith [norm_nonneg z, sq_nonneg z.im, mul_self_le_mul_self (norm_nonneg z) hnorm]
  exact hne (Complex.ext (by simpa using h₁) (by simpa using hin))

private noncomputable abbrev Disk :=
  Metric.ball (0 : ℂ) 1
private noncomputable abbrev ClosedDisk :=
  Metric.closedBall (0 : ℂ) 1

private theorem disk_slit {w : ℂ} (hw : w ∈ Disk) : 1 - w ∈ Complex.slitPlane := by
  apply closed_disk_slit (Metric.ball_subset_closedBall hw)
  rintro rfl
  simp at hw

private theorem compact_bound (v : ℂ → ℝ)
    (h : ∀ a ∈ ClosedDisk, ∃ c, ∀ᶠ w in 𝓝 a, w ∈ Disk → v w ≤ c) :
    ∃ c : ℝ, ∀ w ∈ Disk, v w ≤ c := by
  classical
  choose c hc using h
  let U := fun a (ha : a ∈ ClosedDisk) => {w | w ∈ Disk → v w ≤ c a ha}
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_nhds_subcover' U hc
  refine ⟨∑ a ∈ s, |c a.1 a.2|, ?_⟩
  intro w hw
  obtain ⟨a, ha, hm⟩ := Set.mem_iUnion₂.mp (hs (Metric.ball_subset_closedBall hw))
  exact
    (hm hw).trans
      ((le_abs_self _).trans (Finset.single_le_sum (fun a _ => abs_nonneg (c a.1 a.2)) ha))

private theorem agree_inside {f g : ℂ → ℂ} {a : ℂ} (h : ∀ᶠ w in 𝓝 a, w ∈ Disk → f w = g w) :
    ∀ᶠ w in 𝓝 a, w ∈ Disk → f =ᶠ[𝓝 w] g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with w he hw
  filter_upwards [he, Metric.isOpen_ball.mem_nhds hw] with z hz hm
  exact hz hm

private abbrev ExtendsAt (F : ℂ → ℂ) (a : ℂ) :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧ ∀ᶠ z in 𝓝 a, z ∈ Disk → F z = G z

private noncomputable def compensate (F : ℂ → ℂ) (c₁ c₃ : ℂ) (z : ℂ) :=
  F z - c₁ * rootFun z - c₃ * (rootFun z) ^ 3

private theorem global_residual {F H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (near : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Disk → F z = H (rootFun z))
    (off : ∀ z ∈ ClosedDisk, z ≠ 1 → ExtendsAt F z) :
    ∃ (c₃ : ℂ) (M : ℝ),
      AnalyticOnNhd ℂ (compensate F (deriv H 0) c₃) Disk ∧
        ∀ w ∈ Disk, ‖deriv (deriv (compensate F (deriv H 0) c₃)) w‖ ≤ M := by
  obtain ⟨a, b, c, d, V, hV, he⟩ := five_terms hH
  let g := compensate F (deriv H 0) c
  have outside (z : ℂ) (hz : z ∈ ClosedDisk) (hn : z ≠ 1) : ExtendsAt g z := by
    obtain ⟨G, ha, hG⟩ := off z hz hn
    have hu := root_chart_analytic (closed_disk_slit hz hn)
    refine ⟨compensate G (deriv H 0) c, ?_, ?_⟩
    · unfold compensate
      fun_prop
    · filter_upwards [hG] with w h hw
      simp only [g, compensate, h hw]
  have han : AnalyticOnNhd ℂ g Disk := by
    intro z hz
    obtain ⟨G, hG, heq⟩ :=
      outside z (Metric.ball_subset_closedBall hz) (by rintro rfl; simp at hz)
    exact hG.congr ((agree_inside heq).self_of_nhds hz).symm
  obtain ⟨M, hM⟩ :=
    compact_bound (fun w => ‖deriv (deriv g) w‖)
      (by
        intro z hz
        by_cases hn : z = 1
        · subst z
          have hE : ∀ᶠ w in 𝓝 (1 : ℂ), w ∈ Disk → g w = model a b d V (rootFun w) := by
            filter_upwards [near] with w hw hm
            dsimp [g, compensate, model]
            rw [hw hm, he]
            ring
          have hcont : ContinuousAt (modelDD d V) 0 := by
            have := hV.continuousAt
            have := hV.deriv.continuousAt
            have := hV.deriv.deriv.continuousAt
            unfold modelDD
            fun_prop
          refine ⟨‖modelDD d V 0‖ + 1, ?_⟩
          filter_upwards [agree_inside hE,
            root_cont_one.eventually hV.eventually_analyticAt,
            (hcont.norm.tendsto.comp root_cont_one).eventually_lt_const (lt_add_one _)] with
            w hw hvw hb hm
          rw [(hw hm).deriv.deriv_eq, model_second_deriv a b d (disk_slit hm) hvw]
          exact hb.le
        · obtain ⟨G, hG, hE⟩ := outside z hz hn
          refine ⟨‖deriv (deriv G) z‖ + 1, ?_⟩
          filter_upwards [agree_inside hE,
            hG.deriv.deriv.continuousAt.norm.tendsto.eventually_lt_const
              (lt_add_one _)] with
            w hw hb hm
          simpa only [(hw hm).deriv.deriv_eq] using hb.le)
  exact ⟨c, M, han, hM⟩

private theorem residual_scaled {F : ℂ → ℂ} {M : ℝ} (hf : AnalyticOnNhd ℂ F Disk)
    (hb : ∀ z ∈ Disk, ‖deriv (deriv F) z‖ ≤ M) :
    Tendsto (fun n : ℕ => wimanTaylorCoefficient F n * (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hM := (norm_nonneg _).trans (hb 0 (by simp [Disk]))
  have hsmall :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (2 * M) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hsmall.const_mul (2 * M)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have h := residual_bound F M hf hb (n - 2)
  rw [show n - 2 + 2 = n by omega] at h
  have he : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  rw [he, show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring,
    show (n : ℝ) - 2 + 2 = (n : ℝ) by ring] at h
  have hmul : ‖wimanTaylorCoefficient F n‖ * (n : ℝ) ^ 2 ≤ 2 * M := by
    have hx : 0 < ((n : ℝ) - 1) * n := mul_pos (by linarith) hp
    have hprod := (le_div_iff₀ hx).mp h
    nlinarith [mul_nonneg (norm_nonneg (wimanTaylorCoefficient F n))
        (show 0 ≤ (n : ℝ) * ((n : ℝ) - 2) by positivity)]
  have hex : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (3 / 2 : ℝ) = (2 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hp,
      Real.rpow_two]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _), hex, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hp.le _)

private theorem coeff_compensate (F : ℂ → ℂ) (a c : ℂ) (n : ℕ) (hf : AnalyticAt ℂ F 0) :
    wimanTaylorCoefficient F n =
      wimanTaylorCoefficient (compensate F a c) n + a * wimanTaylorCoefficient rootFun n +
        c * wimanTaylorCoefficient (fun z => rootFun z ^ 3) n := by
  have hroot := root_chart_analytic (z := 0) (by simp)
  have h₁ : ContDiffAt ℂ n F 0 := hf.contDiffAt
  have h₂ : ContDiffAt ℂ n rootFun 0 := hroot.contDiffAt
  have h₃ : ContDiffAt ℂ n (fun z => a * rootFun z) 0 := contDiffAt_const.mul h₂
  have h₄ : ContDiffAt ℂ n (fun z => c * (rootFun z) ^ 3) 0 :=
    contDiffAt_const.mul (h₂.pow _)
  unfold wimanTaylorCoefficient compensate
  rw [iteratedDeriv_fun_sub (h₁.sub h₃) h₄, iteratedDeriv_fun_sub h₁ h₃]
  simp only [iteratedDeriv_const_mul_field]
  ring

private theorem square_root_transfer (F H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0)
    (near : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Disk → F z = H (rootFun z))
    (off : ∀ z ∈ ClosedDisk, z ≠ 1 → ExtendsAt F z) :
    Tendsto (fun n : ℕ => wimanTaylorCoefficient F n * (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop
      (𝓝 (-deriv H 0 / ((2 * √π : ℝ) : ℂ))) := by
  obtain ⟨c, M, ha, hb⟩ := global_residual hH near off
  have h0 := residual_scaled ha hb
  have h1 :
    Tendsto (fun n : ℕ =>
      wimanTaylorCoefficient rootFun n * (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop
      (𝓝 (-((1 / (2 * √π) : ℝ) : ℂ))) := by
    simpa [Function.comp_def, root_coeff] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp root_scaled_limit).neg
  have ht := (h0.add (h1.const_mul (deriv H 0))).add (root_cube_scaled.const_mul c)
  obtain ⟨G, hG, hE⟩ := off 0 (by simp [ClosedDisk]) (by norm_num)
  have hf : AnalyticAt ℂ F 0 :=
    hG.congr ((agree_inside hE).self_of_nhds (by simp [Disk])).symm
  have he (n : ℕ) := coeff_compensate F (deriv H 0) c n hf
  have hl :
    (0 : ℂ) + deriv H 0 * -((1 / (2 * √π) : ℝ) : ℂ) + c * 0 =
      -deriv H 0 / ((2 * √π : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hl] at ht
  apply ht.congr
  intro n
  rw [he n]
  ring

end Transfer

-- After substituting the square-root parameter, the double root becomes a simple implicit
-- equation for the coefficient of its linear term.
namespace Chart

open Filter Set
open scoped Topology ContDiff

private theorem implicit_branch {F : ℂ × ℂ → ℂ} {a b d : ℂ} (hf : AnalyticAt ℂ F (a, b))
    (hd : HasDerivAt (fun v => F (a, v)) d b) (hnd : d ≠ 0) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g a ∧
        g a = b ∧
          (∀ᶠ z in 𝓝 a, F (z, g z) = F (a, b)) ∧
            ∀ᶠ p : ℂ × ℂ in 𝓝 (a, b), F p = F (a, b) ↔ g p.1 = p.2 := by
  have hcd : ContDiffAt ℂ ω F (a, b) := hf.contDiffAt
  let i : ℂ ≃L[ℂ] ℂ := .unitsEquivAut ℂ (.mk0 d hnd)
  have hh :
    HasFDerivAt (fun v => F (a, v)) (fderiv ℂ F (a, b) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ)
      b :=
    hf.differentiableAt.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
  have hd' : HasFDerivAt (fun v => F (a, v)) (i : ℂ →L[ℂ] ℂ) b := hd
  have hinv : (fderiv ℂ F (a, b) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible :=
    ⟨i, hd'.unique hh⟩
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact
    ⟨hcd.implicitFunction pn hinv, (hcd.contDiffAt_implicitFunction pn hinv).analyticAt,
      hcd.implicitFunction_apply_self pn hinv,
      hcd.eventually_apply_implicitFunction pn hinv,
      hcd.eventually_apply_eq_iff_implicitFunction pn hinv⟩

private theorem analytic_fst (z : ℂ × ℂ) : AnalyticAt ℂ Prod.fst z :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
private theorem analytic_snd (z : ℂ × ℂ) : AnalyticAt ℂ Prod.snd z :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
attribute [local fun_prop] analytic_fst analytic_snd

private abbrev Bivar :=
  MvPolynomial (Fin 2) ℂ
private noncomputable abbrev ev (p : Bivar) (x y : ℂ) : ℂ :=
  MvPolynomial.eval ![x, y] p
private noncomputable abbrev dx (p : Bivar) :=
  MvPolynomial.pderiv 0 p
private noncomputable abbrev dy (p : Bivar) :=
  MvPolynomial.pderiv 1 p

private def Jet (ρ τ : ℂ) (p : Bivar) (c l a b : ℂ) : Prop :=
  ∃ H : ℂ × ℂ → ℂ,
    (∀ v, AnalyticAt ℂ H (0, v)) ∧
      ∀ u v : ℂ,
        ev p (ρ * (1 - u ^ 2)) (τ + u * v) =
          c + u * v * l + u ^ 2 * (a + b * v ^ 2 + u * H (u, v))

private theorem jet_add {ρ τ c l a b c' l' a' b' : ℂ} {p q : Bivar} (hp : Jet ρ τ p c l a b)
    (hq : Jet ρ τ q c' l' a' b') : Jet ρ τ (p + q) (c + c') (l + l') (a + a') (b + b') := by
  obtain ⟨H, ha, he⟩ := hp
  obtain ⟨J, ja, je⟩ := hq
  refine ⟨fun z => H z + J z, fun v => (ha v).add (ja v), fun u v => ?_⟩
  simp only [ev, map_add] at he je ⊢
  rw [he, je]
  ring

private theorem jet_mul {ρ τ c l a b c' l' a' b' : ℂ} {p q : Bivar} (hp : Jet ρ τ p c l a b)
    (hq : Jet ρ τ q c' l' a' b') :
    Jet ρ τ (p * q) (c * c') (c * l' + l * c') (c * a' + a * c')
      (c * b' + b * c' + l * l') := by
  obtain ⟨H, ha, he⟩ := hp
  obtain ⟨J, ja, je⟩ := hq
  let L := fun (z : ℂ × ℂ) => a + b * z.2 ^ 2 + z.1 * H z
  let M := fun (z : ℂ × ℂ) => a' + b' * z.2 ^ 2 + z.1 * J z
  refine
    ⟨fun z => c * J z + c' * H z + z.2 * l * M z + z.2 * l' * L z + z.1 * L z * M z, ?_, ?_⟩
  · intro v
    have := ha v
    have := ja v
    dsimp [L, M]
    fun_prop
  · intro u v
    simp only [ev, map_mul] at he je ⊢
    rw [he, je]
    dsimp [L, M]
    ring

private theorem polynomial_jet (ρ τ : ℂ) (p : Bivar) :
    Jet ρ τ p (ev p ρ τ) (ev (dy p) ρ τ) (-ρ * ev (dx p) ρ τ) (ev (dy (dy p)) ρ τ / 2) := by
  classical
    induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨fun _ => 0, fun _ => analyticAt_const, fun _ _ => ?_⟩
    simp [ev, dy, dx]
  | add p q hp hq => convert jet_add hp hq using 1 <;> simp [ev, dy, dx] <;> ring
  | mul_X p i hp =>
    fin_cases i
    · have h : Jet ρ τ (MvPolynomial.X (0 : Fin 2)) ρ 0 (-ρ) 0 := by
        refine ⟨fun _ => 0, fun _ => analyticAt_const, fun u v => ?_⟩
        simp [ev]
        ring
      convert jet_mul hp h using 1 <;> simp [ev, dx, dy] <;> ring
    · have h : Jet ρ τ (MvPolynomial.X (1 : Fin 2)) τ 1 0 0 := by
        refine ⟨fun _ => 0, fun _ => analyticAt_const, fun u v => ?_⟩
        simp [ev]
      convert jet_mul hp h using 1 <;> simp [ev, dx, dy] <;> ring

private theorem dslope_zero (f : ℂ → ℂ) (u : ℂ) : u * dslope f 0 u = f u - f 0 := by
  simpa using sub_smul_dslope f 0 u

private theorem sqrt_chart (ρ τ β : ℂ) (p : Bivar) (hc : ev p ρ τ = 0)
    (hl : ev (dy p) ρ τ = 0) (hb : ev (dy (dy p)) ρ τ ≠ 0) (hn : β ≠ 0)
    (hsq : β ^ 2 * ev (dy (dy p)) ρ τ = 2 * ρ * ev (dx p) ρ τ) :
    ∃ (f h : ℂ → ℂ) (a : ℂ),
      AnalyticAt ℂ f 0 ∧
        AnalyticAt ℂ h 0 ∧
          f 0 = τ ∧
            (∀ᶠ u in 𝓝 0, ev p (ρ * (1 - u ^ 2)) (f u) = 0) ∧
              ∀ u, f u = τ - β * u + a * u ^ 2 + u ^ 3 * h u := by
  obtain ⟨H, hH, he⟩ := polynomial_jet ρ τ p
  let G := fun z : ℂ × ℂ =>
    -ρ * ev (dx p) ρ τ + ev (dy (dy p)) ρ τ / 2 * z.2 ^ 2 + z.1 * H z
  have hg : AnalyticAt ℂ G (0, -β) := by have := hH (-β); dsimp [G]; fun_prop
  have hg0 : G (0, -β) = 0 := by dsimp [G]; linear_combination hsq / 2
  have hgD : HasDerivAt (fun v => G (0, v)) (-β * ev (dy (dy p)) ρ τ) (-β) := by
    simp only [G, zero_mul, add_zero]
    convert
        ((hasDerivAt_id (-β)).pow 2).const_mul (ev (dy (dy p)) ρ τ / 2) |>.const_add
          (-ρ * ev (dx p) ρ τ) using
        1 <;>
      simp
    ring
  obtain ⟨v, hv, hv0, hroot, _⟩ :=
    implicit_branch hg hgD (mul_ne_zero (neg_ne_zero.mpr hn) hb)
  let f := fun u => τ + u * v u
  let w := dslope v 0
  refine
    ⟨f, dslope w 0, w 0, by dsimp [f]; fun_prop, (hv.dslope 0).dslope 0, by simp [f], ?_,
      ?_⟩
  · filter_upwards [hroot] with u hu
    rw [hg0] at hu
    have eq := he u (v u)
    simpa only [hc, hl, mul_zero, zero_add, add_zero,
      show -ρ * ev (dx p) ρ τ + ev (dy (dy p)) ρ τ / 2 * (v u) ^ 2 + u * H (u, v u) = 0 from
          hu] using
      eq
  · intro u
    have h₁ := dslope_zero v u
    have h₂ := dslope_zero w u
    rw [hv0] at h₁
    dsimp [f]
    change u * w u = v u - -β at h₁
    linear_combination -u * h₁ - u ^ 2 * h₂

end Chart

-- A continuous minimum over a compact interval gives a common zero of the polynomial and its
-- vertical derivative inside each certified box.
namespace CriticalBoxes

open Set

private theorem critical_in_box (F : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ t : ℝ) (hxx : x₀ ≤ x₁)
    (ht : t ∈ Icc y₀ y₁) (hf : Continuous (Function.uncurry F)) (hl : F x₀ t ≤ 0)
    (hr : ∀ z ∈ Icc y₀ y₁, 0 ≤ F x₁ z)
    (hs : ∀ x ∈ Icc x₀ x₁, F x t < F x y₀ ∧ F x t < F x y₁) :
    ∃ x ∈ Icc x₀ x₁, ∃ y ∈ Icc y₀ y₁, F x y = 0 ∧ deriv (F x) y = 0 := by
  let g (x : ℝ) := sInf (F x '' Icc y₀ y₁)
  have hmin (x : ℝ) : ∃ y ∈ Icc y₀ y₁, g x = F x y ∧ ∀ z ∈ Icc y₀ y₁, F x y ≤ F x z :=
    isCompact_Icc.exists_sInf_image_eq_and_le ⟨t, ht⟩
      (hf.comp (.prodMk_right x)).continuousOn
  have hg : Continuous g := isCompact_Icc.continuous_sInf hf
  obtain ⟨a, ha, hga, hma⟩ := hmin x₀
  obtain ⟨b, hb, hgb, _⟩ := hmin x₁
  have h0 : (0 : ℝ) ∈ Icc (g x₀) (g x₁) := ⟨hga ▸ (hma t ht).trans hl, hgb ▸ hr b hb⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hxx hg.continuousOn h0
  obtain ⟨y, hy, hgxy, hm⟩ := hmin x
  have hleft : y₀ < y :=
    hy.1.lt_of_ne
      (by
        rintro rfl
        exact (hs x hx).1.not_ge (hm t ht))
  have hright : y < y₁ :=
    hy.2.lt_of_ne
      (by
        rintro rfl
        exact (hs x hx).2.not_ge (hm t ht))
  have hlmin : IsLocalMin (F x) y :=
    (show IsMinOn (F x) (Icc y₀ y₁) y from isMinOn_iff.mpr hm).isLocalMin
      (Icc_mem_nhds hleft hright)
  exact ⟨x, hx, y, hy, hgxy.symm.trans he, hlmin.deriv_eq_zero⟩

private def cubicP (x y : ℝ) :=
  x ^ 2 * (x - 1) * y ^ 3 + 2 * x * y ^ 2 - (x + 1) * y + 1

private def quinticP (m : ℕ) (x y : ℝ) := Regular.regularPoly x (x ^ m) y

private theorem centered_box (P : ℝ → ℝ → ℝ) (a b h k : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hcont : Continuous (Function.uncurry P)) (hl : P (a - h) b ≤ 0)
    (hr : ∀ t ∈ Icc (-k) k, 0 ≤ P (a + h) (b + t))
    (hb :
      ∀ s ∈ Icc (-h) h,
        0 < P (a + s) (b - k) - P (a + s) b ∧ 0 < P (a + s) (b + k) - P (a + s) b) :
    ∃ x ∈ Icc (a - h) (a + h), ∃ y ∈ Icc (b - k) (b + k), P x y = 0 ∧ deriv (P x) y = 0 := by
  apply
    critical_in_box P (a - h) (a + h) (b - k) (b + k) b (by linarith)
      ⟨by linarith, by linarith⟩ hcont hl
  · rintro z ⟨h₁, h₂⟩
    simpa using hr (z - b) ⟨by linarith, by linarith⟩
  · rintro x ⟨h₁, h₂⟩
    simpa [sub_pos] using hb (x - a) ⟨by linarith, by linarith⟩

private theorem scaled_box (P : ℝ → ℝ → ℝ) (a b h k : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hcont : Continuous (Function.uncurry P)) (hl : P (a - h) b ≤ 0)
    (hr : ∀ t ∈ Icc (-1) 1, 0 ≤ P (a + h) (b + k * t))
    (hb :
      ∀ s ∈ Icc (-1) 1,
        0 < P (a + h * s) (b - k) - P (a + h * s) b ∧
          0 < P (a + h * s) (b + k) - P (a + h * s) b) :
    ∃ x ∈ Icc (a - h) (a + h), ∃ y ∈ Icc (b - k) (b + k), P x y = 0 ∧ deriv (P x) y = 0 := by
  apply centered_box _ _ _ _ _ hh.le hk.le hcont hl
  · rintro t ⟨hl, hu⟩
    have htk : t / k ∈ Icc (-1) 1 :=
      ⟨(le_div_iff₀ hk).mpr (by linarith), (div_le_iff₀ hk).mpr (by linarith)⟩
    simpa [mul_div_cancel₀ _ hk.ne'] using hr (t / k) htk
  · rintro t ⟨hl, hu⟩
    have hth : t / h ∈ Icc (-1) 1 :=
      ⟨(le_div_iff₀ hh).mpr (by linarith), (div_le_iff₀ hh).mpr (by linarith)⟩
    simpa [mul_div_cancel₀ _ hh.ne'] using hb (t / h) hth

private theorem numeric_bounds {x fx fyy g eg w ew : ℝ} (hx : 0 < x) (hp : 0 < fyy)
    (h1 : (w - ew) * x ≤ 1) (h2 : 1 ≤ (w + ew) * x) (hg : 0 ≤ g + eg)
    (h3 : (g - eg) ^ 2 * (2 * Real.pi * fyy) ≤ x * fx)
    (h4 : x * fx ≤ (g + eg) ^ 2 * (2 * Real.pi * fyy)) :
    |1 / x - w| ≤ ew ∧ |Real.sqrt (x * fx / (2 * Real.pi * fyy)) - g| ≤ eg := by
  have hden : 0 < 2 * Real.pi * fyy := by positivity
  have hwlo := (le_div_iff₀ hx).mpr h1
  have hwhi := (div_le_iff₀ hx).mpr h2
  have hglo := Real.le_sqrt_of_sq_le ((le_div_iff₀ hden).mpr h3)
  have hghi := Real.sqrt_le_iff.mpr ⟨hg, (div_le_iff₀ hden).mpr h4⟩
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end CriticalBoxes

namespace ZigzagConstants

open Set CriticalBoxes

private theorem cubic_box :
    let a : ℝ := 0.216885931212677746761303
    let b : ℝ := 1.828649053069187995412528
    ∃ x ∈ Icc (a - 1e-18) (a + 1e-18),
      ∃ y ∈ Icc (b - 1e-14) (b + 1e-14), cubicP x y = 0 ∧ deriv (cubicP x) y = 0 := by
  dsimp only
  apply centered_box
  · norm_num
  · norm_num
  · unfold cubicP
    fun_prop
  · norm_num [cubicP]
  · rintro t ⟨hl, hu⟩
    unfold cubicP
    ring_nf
    field_simp
    ring_nf
    dyadic_interval [prec := 160]
  · rintro s ⟨hl, hu⟩
    constructor <;>
      (unfold cubicP; ring_nf; field_simp; ring_nf; dyadic_interval [prec := 160])

private def pX (x y : ℝ) :=
  y * ((-1) + y * ((2) + y * ((x * (-2 + x * (3))))))

private def pY (x y : ℝ) :=
  (-1 + x * (-1)) + y * ((x * (4)) + y * ((x * (x * (-3 + x * (3))))))

private def pYY (x y : ℝ) :=
  (x * (4)) + y * ((x * (x * (-6 + x * (6)))))

private theorem dx (x y : ℝ) : deriv (fun t => cubicP t y) x = pX x y := by
  unfold cubicP pX
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add, deriv_fun_sub]
  ring_nf

private theorem dy (x y : ℝ) : deriv (cubicP x) y = pY x y := by
  unfold cubicP pY
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add, deriv_fun_sub]
  ring_nf

private theorem dyy (x y : ℝ) : deriv (pY x) y = pYY x y := by
  unfold pY pYY
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_add]
  ring_nf

-- Check the derivative bounds on the entire rational box, not only at its center.
set_option maxHeartbeats 2000000 in
-- The interval tactic evaluates the normalized polynomial and its two partial derivatives.
private theorem local_critical_constants :
    ∃ x y : ℝ,
      (0 < x ∧ x < 1 / 3) ∧
        (4 / 3 < y ∧ y < 2) ∧
          cubicP x y = 0 ∧
            deriv (cubicP x) y = 0 ∧
              0 < deriv (fun t => cubicP t y) x ∧
                0 < deriv (deriv (cubicP x)) y ∧
                  |1 / x - 4.6107186| ≤ 5e-8 ∧
                    |Real.sqrt
                            (x * deriv (fun t => cubicP t y) x /
                              (2 * Real.pi * deriv (deriv (cubicP x)) y)) -
                          0.47820183| ≤
                      5e-9 := by
  obtain ⟨x, ⟨xl, xu⟩, y, ⟨yl, yu⟩, hzero, hder⟩ := cubic_box
  refine ⟨x, y, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hzero, hder, ?_⟩
  rw [dx, show deriv (cubicP x) = pY x from funext (dy x), dyy]
  have hpi₁ := Real.pi_gt_d20
  have hpi₂ := Real.pi_lt_d20
  have hx : 0 < x := by dyadic_interval [prec := 120]
  have hfx : 0 < pX x y := by unfold pX; dyadic_interval [prec := 120]
  have hfyy : 0 < pYY x y := by unfold pYY; dyadic_interval [prec := 120]
  refine ⟨hfx, hfyy, numeric_bounds hx hfyy ?_ ?_ (by norm_num) ?_ ?_⟩
  · dyadic_interval [prec := 120]
  · dyadic_interval [prec := 120]
  · unfold pX pYY
    dyadic_interval [prec := 120]
  · unfold pX pYY
    dyadic_interval [prec := 120]

end ZigzagConstants

namespace TwoRegularConstants

open Set CriticalBoxes

set_option exponentiation.threshold 640 in
private theorem quintic2_box :
    let a : ℝ := 0.243828249819120568114853
    let b : ℝ := 1.569025948001062942908684
    ∃ x ∈ Icc (a - 1e-18) (a + 1e-18),
      ∃ y ∈ Icc (b - 1e-14) (b + 1e-14), quinticP 2 x y = 0 ∧ deriv (quinticP 2 x) y = 0 := by
  dsimp only
  apply scaled_box
  · norm_num
  · norm_num
  · unfold quinticP Regular.regularPoly
    fun_prop
  · norm_num [quinticP, Regular.regularPoly]
  · rintro t ⟨hl, hu⟩
    apply le_of_lt
    apply pos_of_mul_pos_right (a := (10 : ℝ) ^ 600) _ (by positivity)
    unfold quinticP Regular.regularPoly
    ring_nf
    dyadic_interval
  · rintro t ⟨hl, hu⟩
    constructor <;> apply pos_of_mul_pos_right (a := (10 : ℝ) ^ 600) _ (by positivity) <;>
          unfold quinticP Regular.regularPoly <;>
        ring_nf <;>
      dyadic_interval

private def pX (x y : ℝ) :=
  (-1 + x * (-6 + x * (9 + x * (12 + x * (-15 + x * (-6 + x * (7))))))) +
    y *
      ((-3 +
          x *
            (22 +
              x *
                (6 + x * (-84 + x * (30 + x * (78 + x * (-42 + x * (-16 + x * (9))))))))) +
        y *
          ((5 +
              x *
                (-12 +
                  x *
                    (-63 +
                      x *
                        (140 + x * (50 + x * (-240 + x * (77 + x * (88 + x * (-45))))))))) +
            y *
              ((x *
                  (-16 +
                    x *
                      (81 +
                        x *
                          (-56 +
                            x * (-215 + x * (312 + x * (35 + x * (-240 + x * (99))))))))) +
                y *
                  ((x *
                      (x *
                        (12 +
                          x *
                            (-92 +
                              x *
                                (205 + x * (-84 + x * (-238 + x * (296 + x * (-99))))))))) +
                    y *
                      ((x *
                        (x *
                          (x *
                            (x *
                              (20 + x * (-96 + x * (168 + x * (-128 + x * (36))))))))))))))

private def pY (x y : ℝ) :=
  (-1 +
      x *
        (-3 +
          x *
            (11 +
              x * (2 + x * (-21 + x * (6 + x * (13 + x * (-6 + x * (-2 + x * (1)))))))))) +
    y *
      ((x *
          (10 +
            x *
              (-12 +
                x *
                  (-42 +
                    x * (70 + x * (20 + x * (-80 + x * (22 + x * (22 + x * (-10)))))))))) +
        y *
          ((x *
              (x *
                (-24 +
                  x *
                    (81 +
                      x *
                        (-42 +
                          x * (-129 + x * (156 + x * (15 + x * (-90 + x * (33)))))))))) +
            y *
              ((x *
                  (x *
                    (x *
                      (16 +
                        x *
                          (-92 +
                            x *
                              (164 + x * (-56 + x * (-136 + x * (148 + x * (-44)))))))))) +
                y *
                  ((x *
                    (x *
                      (x *
                        (x *
                          (x * (20 + x * (-80 + x * (120 + x * (-80 + x * (20))))))))))))))

private def pYY (x y : ℝ) :=
  (x *
      (10 +
        x *
          (-12 +
            x *
              (-42 + x * (70 + x * (20 + x * (-80 + x * (22 + x * (22 + x * (-10)))))))))) +
    y *
      ((x *
          (x *
            (-48 +
              x *
                (162 +
                  x *
                    (-84 + x * (-258 + x * (312 + x * (30 + x * (-180 + x * (66)))))))))) +
        y *
          ((x *
              (x *
                (x *
                  (48 +
                    x *
                      (-276 +
                        x * (492 + x * (-168 + x * (-408 + x * (444 + x * (-132)))))))))) +
            y *
              ((x *
                (x *
                  (x *
                    (x * (x * (80 + x * (-320 + x * (480 + x * (-320 + x * (80)))))))))))))

private theorem dx (x y : ℝ) : deriv (fun t => quinticP 2 t y) x = pX x y := by
  unfold quinticP Regular.regularPoly pX
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add, deriv_fun_sub]
  ring_nf

private theorem dy (x y : ℝ) : deriv (quinticP 2 x) y = pY x y := by
  unfold quinticP Regular.regularPoly pY
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add, deriv_fun_sub]
  ring_nf

private theorem dyy (x y : ℝ) : deriv (pY x) y = pYY x y := by
  unfold pY pYY
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_add]
  ring_nf

-- Check the derivative bounds on the entire rational box, not only at its center.
set_option maxHeartbeats 2000000 in
-- The interval tactic evaluates the normalized polynomial and its two partial derivatives.
private theorem local_critical_constants :
    ∃ x y : ℝ,
      (0 < x ∧ x < 1 / 3) ∧
        (4 / 3 < y ∧ y < 2) ∧
          quinticP 2 x y = 0 ∧
            deriv (quinticP 2 x) y = 0 ∧
              0 < deriv (fun t => quinticP 2 t y) x ∧
                0 < deriv (deriv (quinticP 2 x)) y ∧
                  |1 / x - 4.1012475| ≤ 5e-8 ∧
                    |Real.sqrt
                            (x * deriv (fun t => quinticP 2 t y) x /
                              (2 * Real.pi * deriv (deriv (quinticP 2 x)) y)) -
                          0.250536155| ≤
                      5e-10 := by
  obtain ⟨x, ⟨xl, xu⟩, y, ⟨yl, yu⟩, hzero, hder⟩ := quintic2_box
  refine ⟨x, y, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hzero, hder, ?_⟩
  rw [dx, show deriv (quinticP 2 x) = pY x from funext (dy x), dyy]
  have hpi₁ := Real.pi_gt_d20
  have hpi₂ := Real.pi_lt_d20
  have hx : 0 < x := by dyadic_interval [prec := 120]
  have hfx : 0 < pX x y := by unfold pX; dyadic_interval [prec := 120]
  have hfyy : 0 < pYY x y := by unfold pYY; dyadic_interval [prec := 120]
  refine ⟨hfx, hfyy, numeric_bounds hx hfyy ?_ ?_ (by norm_num) ?_ ?_⟩
  · dyadic_interval [prec := 120]
  · dyadic_interval [prec := 120]
  · unfold pX pYY
    dyadic_interval [prec := 120]
  · unfold pX pYY
    dyadic_interval [prec := 120]

end TwoRegularConstants

namespace ThreeRegularConstants

open Set CriticalBoxes

set_option exponentiation.threshold 640 in
private theorem quintic3_box :
    let a : ℝ := 0.283514971249410930693348
    let b : ℝ := 1.556938511654349751058709
    ∃ x ∈ Icc (a - 1e-18) (a + 1e-18),
      ∃ y ∈ Icc (b - 1e-14) (b + 1e-14), quinticP 3 x y = 0 ∧ deriv (quinticP 3 x) y = 0 := by
  dsimp only
  apply scaled_box
  · norm_num
  · norm_num
  · unfold quinticP Regular.regularPoly
    fun_prop
  · norm_num [quinticP, Regular.regularPoly]
  · rintro t ⟨hl, hu⟩
    apply le_of_lt
    apply pos_of_mul_pos_right (a := (10 : ℝ) ^ 600) _ (by positivity)
    unfold quinticP Regular.regularPoly
    ring_nf
    dyadic_interval
  · rintro t ⟨hl, hu⟩
    constructor <;> apply pos_of_mul_pos_right (a := (10 : ℝ) ^ 600) _ (by positivity) <;>
          unfold quinticP Regular.regularPoly <;>
        ring_nf <;>
      dyadic_interval

private def pX (x y : ℝ) :=
  (-1 +
      x * (x * (-9 + x * (12 + x * (x * (18 + x * (-21 + x * (x * (-9 + x * (10)))))))))) +
    y *
      ((-3 +
          x *
            (16 +
              x *
                (x *
                  (20 +
                    x *
                      (-90 +
                        x *
                          (18 +
                            x *
                              (x *
                                (96 +
                                  x *
                                    (-18 + x * (-30 + x * (-22 + x * (x * (13))))))))))))) +
        y *
          ((5 +
              x *
                (-12 +
                  x *
                    (-33 +
                      x *
                        (20 +
                          x *
                            (85 +
                              x *
                                (48 +
                                  x *
                                    (-112 +
                                      x *
                                        (-128 +
                                          x *
                                            (72 + x * (60 + x * (55 + x * (-60)))))))))))) +
            y *
              ((x *
                  (-16 +
                    x *
                      (81 +
                        x *
                          (-88 +
                            x *
                              (15 +
                                x *
                                  (-180 +
                                    x *
                                      (308 +
                                        x *
                                          (-48 + x * (27 + x * (-220 + x * (121))))))))))) +
                y *
                  ((x *
                      (x *
                        (12 +
                          x *
                            (-92 +
                              x *
                                (205 +
                                  x *
                                    (-150 +
                                      x * (70 + x * (-232 + x * (297 + x * (-110)))))))))) +
                    y *
                      ((x *
                        (x *
                          (x *
                            (x *
                              (20 + x * (-96 + x * (168 + x * (-128 + x * (36))))))))))))))

private def pY (x y : ℝ) :=
  (-1 +
      x *
        (-3 +
          x *
            (8 +
              x *
                (x *
                  (5 +
                    x *
                      (-18 +
                        x *
                          (3 +
                            x *
                              (x *
                                (12 +
                                  x * (-2 + x * (-3 + x * (-2 + x * (x * (1)))))))))))))) +
    y *
      ((x *
          (10 +
            x *
              (-12 +
                x *
                  (-22 +
                    x *
                      (10 +
                        x *
                          (34 +
                            x *
                              (16 +
                                x *
                                  (-32 +
                                    x *
                                      (-32 +
                                        x *
                                          (16 + x * (12 + x * (10 + x * (-10))))))))))))) +
        y *
          ((x *
              (x *
                (-24 +
                  x *
                    (81 +
                      x *
                        (-66 +
                          x *
                            (9 +
                              x *
                                (-90 +
                                  x *
                                    (132 +
                                      x * (-18 + x * (9 + x * (-66 + x * (33)))))))))))) +
            y *
              ((x *
                  (x *
                    (x *
                      (16 +
                        x *
                          (-92 +
                            x *
                              (164 +
                                x *
                                  (-100 +
                                    x * (40 + x * (-116 + x * (132 + x * (-44))))))))))) +
                y *
                  ((x *
                    (x *
                      (x *
                        (x *
                          (x * (20 + x * (-80 + x * (120 + x * (-80 + x * (20))))))))))))))

private def pYY (x y : ℝ) :=
  (x *
      (10 +
        x *
          (-12 +
            x *
              (-22 +
                x *
                  (10 +
                    x *
                      (34 +
                        x *
                          (16 +
                            x *
                              (-32 +
                                x *
                                  (-32 +
                                    x * (16 + x * (12 + x * (10 + x * (-10))))))))))))) +
    y *
      ((x *
          (x *
            (-48 +
              x *
                (162 +
                  x *
                    (-132 +
                      x *
                        (18 +
                          x *
                            (-180 +
                              x *
                                (264 +
                                  x * (-36 + x * (18 + x * (-132 + x * (66)))))))))))) +
        y *
          ((x *
              (x *
                (x *
                  (48 +
                    x *
                      (-276 +
                        x *
                          (492 +
                            x *
                              (-300 +
                                x * (120 + x * (-348 + x * (396 + x * (-132))))))))))) +
            y *
              ((x *
                (x *
                  (x *
                    (x * (x * (80 + x * (-320 + x * (480 + x * (-320 + x * (80)))))))))))))

private theorem dx (x y : ℝ) : deriv (fun t => quinticP 3 t y) x = pX x y := by
  unfold quinticP Regular.regularPoly pX
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add, deriv_fun_sub]
  ring_nf

private theorem dy (x y : ℝ) : deriv (quinticP 3 x) y = pY x y := by
  unfold quinticP Regular.regularPoly pY
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add, deriv_fun_sub]
  ring_nf

private theorem dyy (x y : ℝ) : deriv (pY x) y = pYY x y := by
  unfold pY pYY
  simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_add]
  ring_nf

-- Check the derivative bounds on the entire rational box, not only at its center.
set_option maxHeartbeats 2000000 in
-- The interval tactic evaluates the normalized polynomial and its two partial derivatives.
private theorem local_critical_constants :
    ∃ x y : ℝ,
      (0 < x ∧ x < 1 / 3) ∧
        (4 / 3 < y ∧ y < 2) ∧
          quinticP 3 x y = 0 ∧
            deriv (quinticP 3 x) y = 0 ∧
              0 < deriv (fun t => quinticP 3 t y) x ∧
                0 < deriv (deriv (quinticP 3 x)) y ∧
                  |1 / x - 3.5271506| ≤ 5e-8 ∧
                    |Real.sqrt
                            (x * deriv (fun t => quinticP 3 t y) x /
                              (2 * Real.pi * deriv (deriv (quinticP 3 x)) y)) -
                          0.19005341| ≤
                      5e-9 := by
  obtain ⟨x, ⟨xl, xu⟩, y, ⟨yl, yu⟩, hzero, hder⟩ := quintic3_box
  refine ⟨x, y, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hzero, hder, ?_⟩
  rw [dx, show deriv (quinticP 3 x) = pY x from funext (dy x), dyy]
  have hpi₁ := Real.pi_gt_d20
  have hpi₂ := Real.pi_lt_d20
  have hx : 0 < x := by dyadic_interval [prec := 120]
  have hfx : 0 < pX x y := by unfold pX; dyadic_interval [prec := 120]
  have hfyy : 0 < pYY x y := by unfold pYY; dyadic_interval [prec := 120]
  refine ⟨hfx, hfyy, numeric_bounds hx hfyy ?_ ?_ (by norm_num) ?_ ?_⟩
  · dyadic_interval [prec := 120]
  · dyadic_interval [prec := 120]
  · unfold pX pYY
    dyadic_interval [prec := 120]
  · unfold pX pYY
    dyadic_interval [prec := 120]

end ThreeRegularConstants

-- Maximize the feasible real parameter over nonnegative supersolutions. The scalar residual
-- then has a local minimum at a fixed point.
namespace Radius

open Finset Set Filter
open scoped Topology

private def idx (k : Option ℕ) :=
  k.getD 0
private def joint {A : Type*} [Semiring A] (k : Option ℕ) : A :=
  if k.isSome then 1 else 0
private def gap {A : Type*} [Semiring A] (k : Option ℕ) : A :=
  if k.isSome then 0 else 1
private def pref {A : Type*} [Semiring A] (k : Option ℕ) (x : A) :=
  ∑ i ∈ range (idx k + 1), x ^ i
private def step {A : Type*} [CommSemiring A] (k : Option ℕ) (x a u v : A) : Fin 3 → A :=
  let h := gap k + a
  let r := pref k x + a
  ![x ^ (idx k) + a + x * ((h + u + v) * r + joint k * (h + u) * u),
    (h + u) * r + joint k * h * u, (h + u) * (r + u) + joint k * h * (v + h)]

private theorem pref_one_le (k : Option ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ pref k x := by
  unfold pref
  simpa using
    (single_le_sum (s := range (idx k + 1)) (f := fun i => x ^ i)
      (fun i _ => pow_nonneg hx i) (show 0 ∈ range (idx k + 1) by simp))

private theorem pref_small (k : Option ℕ) : pref k (1 / 100 : ℝ) ≤ 2 := by
  have h := geom_sum_mul_neg (1 / 100 : ℝ) (idx k + 1)
  change pref k (1 / 100 : ℝ) * (1 - 1 / 100) = 1 - _ at h
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (idx k + 1)]

private def Feasible (k : Option ℕ) (x : ℝ) (w : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i, x * step k x (w 0) (w 1) (w 2) i ≤ w i

private theorem feasible_small (k : Option ℕ) : Feasible k (1 / 100) (fun _ => 1) := by
  have h := pref_small k
  have h₁ := pref_one_le k (by norm_num : 0 ≤ (1 / 100 : ℝ))
  have hp : (1 / 100 : ℝ) ^ (idx k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · exact fun _ => zero_le_one
  · intro i
    fin_cases i <;> cases k <;>
          simp only [step, joint, gap, Option.isSome_none, Option.isSome_some,
            Bool.false_eq_true, ite_true, ite_false, zero_add, one_mul, zero_mul,
            add_zero] <;>
        dsimp <;>
      nlinarith

private theorem feasible_bounds {k : Option ℕ} {x : ℝ} {w : Fin 3 → ℝ} (hx : 1 / 100 ≤ x)
    (hf : Feasible k x w) :
    0 < w 0 ∧
      x * (pref k x + w 0 + joint k * (gap k + w 0)) < 1 ∧ x < 1 ∧ ∀ i, w i ≤ 10000 := by
  let a := w 0
  let u := w 1
  let v := w 2
  have ha := hf.1 (0 : Fin 3)
  have hu := hf.1 (1 : Fin 3)
  have hv := hf.1 (2 : Fin 3)
  change 0 ≤ a at ha
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  have hx' : 0 < x := by linarith
  have hS := pref_one_le k hx'.le
  have hε : 0 ≤ (joint k : ℝ) := by cases k <;> simp [joint]
  have hδ : 0 ≤ (gap k : ℝ) := by cases k <;> simp [gap]
  let h : ℝ := gap k + a
  let r := pref k x + a
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hH : 0 ≤ h := by dsimp [h]; linarith
  have h0 : x * (x ^ (idx k) + a + x * ((h + u + v) * r + joint k * (h + u) * u)) ≤ a :=
    hf.2 0
  have h1 : x * ((h + u) * r + joint k * h * u) ≤ u := hf.2 1
  have hbase : x * x ^ (idx k) + x ^ 2 * ((h + u + v) * r) ≤ a := by
    nlinarith only [h0, mul_nonneg hx'.le ha,
      show 0 ≤ x ^ 2 * (joint k * (h + u) * u) by positivity]
  have ha' : 0 < a := by
    nlinarith [hbase, mul_pos hx' (pow_pos hx' (idx k)),
      show 0 ≤ x ^ 2 * ((h + u + v) * r) by positivity]
  have hH' : 0 < h := by dsimp [h]; linarith
  have hr' : 0 < r := by linarith
  have hu' : 0 < u := by
    have hp : 0 < x * h * r := by positivity
    have hnu : 0 ≤ x * u * r := by positivity
    have hne : 0 ≤ x * joint k * h * u := by positivity
    nlinarith only [h1, hp, hnu, hne]
  have hK : x * (r + joint k * h) < 1 := by
    apply (mul_lt_mul_iff_left₀ hu').mp
    have hp : 0 < x * h * r := by positivity
    nlinarith only [h1, hp]
  have hxr : x * r < 1 := by nlinarith [hK, show 0 ≤ x * joint k * h by positivity]
  have hx1 : x < 1 := by nlinarith [mul_le_mul_of_nonneg_left hr hx'.le]
  have ha100 : a ≤ 100 := by
    have hs : x * a < 1 := by
      dsimp [r] at hxr
      nlinarith [mul_nonneg hx'.le (show 0 ≤ pref k x by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hx ha]
  have hUV : x ^ 2 * (u + v) * r ≤ a := by
    have hp : 0 ≤ x * x ^ (idx k) := by positivity
    have hq : 0 ≤ x ^ 2 * h * r := by positivity
    nlinarith only [hbase, hp, hq]
  have har : a ≤ r := by dsimp [r]; linarith
  have hUV' : x ^ 2 * (u + v) ≤ 1 :=
    (mul_le_mul_iff_left₀ hr').mp (by simpa using hUV.trans har)
  have hx2 : (1 / 100 : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
  have := mul_le_mul_of_nonneg_right hx2 (add_nonneg hu hv)
  refine ⟨ha', hK, hx1, ?_⟩
  intro i
  fin_cases i <;>
    first
    | exact ha100.trans (by norm_num)
    | change u ≤ 10000; linarith
    | change v ≤ 10000; linarith

private theorem feasible_max (k : Option ℕ) :
    ∃ ρ : ℝ, 1 / 100 ≤ ρ ∧ ρ < 1 ∧ (∃ w, Feasible k ρ w) ∧ ∀ x w, Feasible k x w → x ≤ ρ := by
  classical
  let T := (Icc (1 / 100 : ℝ) 1) ×ˢ (Icc (0 : Fin 3 → ℝ) (fun _ => 10000))
  let F := {p : ℝ × (Fin 3 → ℝ) | Feasible k p.1 p.2}
  have hc (i : Fin 3) :
    Continuous (fun p : ℝ × (Fin 3 → ℝ) => p.1 * step k p.1 (p.2 0) (p.2 1) (p.2 2) i) := by
    fin_cases i <;> dsimp [step, pref] <;> fun_prop
  have hCF : IsClosed F := by
    change
      IsClosed
        ({p : ℝ × (Fin 3 → ℝ) | ∀ i, 0 ≤ p.2 i} ∩
          {p | ∀ i, p.1 * step k p.1 (p.2 0) (p.2 1) (p.2 2) i ≤ p.2 i})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop))
    · rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le (hc i) (by fun_prop))
  have hK : IsCompact (T ∩ F) := (isCompact_Icc.prod isCompact_Icc).inter_right hCF
  have hne : (T ∩ F).Nonempty :=
    ⟨(1 / 100, fun _ => 1),
      ⟨⟨le_rfl, by norm_num⟩, ⟨fun _ => zero_le_one, fun _ => by norm_num⟩⟩,
      feasible_small k⟩
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne (continuous_fst.continuousOn)
  have hx : 1 / 100 ≤ p.1 := hp.1.1.1
  have hF : Feasible k p.1 p.2 := hp.2
  refine ⟨p.1, hx, (feasible_bounds hx hF).2.2.1, ⟨p.2, hF⟩, fun x w h => ?_⟩
  by_cases hsmall : x < 1 / 100
  · exact hsmall.le.trans hx
  · have hh := feasible_bounds (not_lt.mp hsmall) h
    exact
      hmax (show (x, w) ∈ T ∩ F from ⟨⟨⟨not_lt.mp hsmall, hh.2.2.1.le⟩, h.1, hh.2.2.2⟩, h⟩)

private def denL {A : Type*} [Ring A] (k : Option ℕ) (x a : A) :=
  1 - x * joint k * (gap k + a)
private def denK {A : Type*} [Ring A] (k : Option ℕ) (x a : A) :=
  1 - x * (pref k x + a + joint k * (gap k + a))
private def auxU {A : Type*} [Field A] (k : Option ℕ) (x a : A) :=
  x * (gap k + a) * (pref k x + a) / denK k x a
private def auxV {A : Type*} [Field A] (k : Option ℕ) (x a : A) :=
  let h := gap k + a
  let u := auxU k x a
  x * ((h + u) * (pref k x + a + u) + joint k * h ^ 2) / denL k x a
private def Phi {A : Type*} [Field A] (k : Option ℕ) (x a : A) :=
  x * step k x a (auxU k x a) (auxV k x a) 0

private theorem aux_fixed {A : Type*} [Field A] {x a : A} (k : Option ℕ)
    (hK : denK k x a ≠ 0) (hL : denL k x a ≠ 0) :
    auxU k x a = x * step k x a (auxU k x a) (auxV k x a) 1 ∧
      auxV k x a = x * step k x a (auxU k x a) (auxV k x a) 2 := by
  dsimp [step, auxV, auxU]
  constructor <;> field_simp [hK, hL] <;> simp only [denK, denL] <;> ring

private theorem aux_of_fixed {A : Type*} [Field A] {x a u v : A} (k : Option ℕ)
    (hK : denK k x a ≠ 0) (hL : denL k x a ≠ 0) (hu : u = x * step k x a u v 1)
    (hv : v = x * step k x a u v 2) : auxU k x a = u ∧ auxV k x a = v := by
  have he : auxU k x a = u := by
    unfold auxU
    rw [div_eq_iff hK]
    dsimp [step] at hu
    unfold denK
    linear_combination -hu
  refine ⟨he, ?_⟩
  unfold auxV
  rw [he, div_eq_iff hL]
  dsimp [step] at hv
  unfold denL
  linear_combination -hv

private theorem denL_pos {k : Option ℕ} {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hK : 0 < denK k x a) : 0 < denL k x a := by
  have hs := pref_one_le k hx
  unfold denK at hK
  unfold denL
  nlinarith [mul_nonneg hx (show 0 ≤ pref k x + a by linarith)]

private theorem feasible_of_scalar {k : Option ℕ} {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hK : 0 < denK k x a) (he : Phi k x a ≤ a) :
    Feasible k x ![a, auxU k x a, auxV k x a] := by
  have hL := denL_pos hx ha hK
  have hs := pref_one_le k hx
  have hδ : 0 ≤ (gap k : ℝ) := by cases k <;> simp [gap]
  have hε : 0 ≤ (joint k : ℝ) := by cases k <;> simp [joint]
  have hr : 0 < pref k x + a := by linarith
  have hu : 0 ≤ auxU k x a := by unfold auxU; positivity
  have hv : 0 ≤ auxV k x a := by dsimp [auxV]; positivity
  have hh := aux_fixed k hK.ne' hL.ne'
  constructor
  · intro i
    fin_cases i <;>
      first
      | exact ha
      | exact hu
      | exact hv
  · intro i
    fin_cases i <;>
      first
      | exact he
      | exact hh.1.ge
      | exact hh.2.ge

private theorem scalar_min_at_max {k : Option ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hmax : ∀ x w, Feasible k x w → x ≤ ρ) {a : ℝ} (ha : 0 ≤ a) (hK : 0 < denK k ρ a) :
    a ≤ Phi k ρ a := by
  by_contra! hh
  have hL := denL_pos hρ.le ha hK
  have hcont : ContinuousAt (fun z : ℝ => Phi k z a) ρ := by
    have hK' := hK.ne'
    have hL' := hL.ne'
    dsimp [Phi, step, auxV, auxU, denK, denL, pref] at *
    fun_prop (disch := assumption)
  have hden : Continuous (fun x : ℝ => denK k x a) := by unfold denK pref; fun_prop
  have hev : ∀ᶠ x in 𝓝 ρ, x > 0 ∧ denK k x a > 0 ∧ Phi k x a < a :=
    (lt_mem_nhds hρ).and
      ((hden.tendsto ρ).eventually_const_lt hK |>.and
        (hcont.tendsto.eventually_lt_const hh))
  obtain ⟨x, hx, hx'⟩ :=
    (eventually_nhdsWithin_iff.mpr (hev.mono fun x hx _ => hx) :
            ∀ᶠ x in 𝓝[>] ρ, x > 0 ∧ denK k x a > 0 ∧ Phi k x a < a).and
        self_mem_nhdsWithin |>.exists
  exact (not_le.mpr hx') (hmax x _ (feasible_of_scalar hx.1.le ha hx.2.1 hx.2.2.le))

end Radius

-- Evaluate the formal identities by absolutely convergent Cauchy products, including on the
-- closed convergence disk.
namespace Series

open Filter Set Finset PowerSeries
open scoped Topology NNReal
private abbrev PS :=
  PowerSeries ℤ
private noncomputable def summand {K : Type*} [RCLike K] (p : PS) (z : K) (n : ℕ) : K :=
  ((coeff n p : ℤ) : K) * z ^ n
private abbrev EvalAt {K : Type*} [RCLike K] (p : PS) (z v : K) :=
  HasSum (summand p z) v

private theorem eval_add {K : Type*} [RCLike K] {p q : PS} {z v t : K} (hp : EvalAt p z v)
    (hq : EvalAt q z t) : EvalAt (p + q) z (v + t) := by
  exact (hp.add hq).congr_fun (fun n => by simp [summand, add_mul])

private theorem eval_mul {K : Type*} [RCLike K] {p q : PS} {z v t : K} (hp : EvalAt p z v)
    (hq : EvalAt q z t) : EvalAt (p * q) z (v * t) := by
  have h := hasSum_sum_range_mul_of_summable_norm hp.summable.norm hq.summable.norm
  rw [hp.tsum_eq, hq.tsum_eq] at h
  apply h.congr_fun
  intro n
  unfold summand
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have hpow : z ^ n = z ^ i * z ^ (n - i) := by
    rw [← pow_add, show i + (n - i) = n by have := mem_range.mp hi; omega]
  rw [hpow]
  ring

private theorem eval_nat {K : Type*} [RCLike K] (z : K) (c : ℕ) : EvalAt (c : PS) z c := by
  apply (hasSum_ite_eq 0 (c : K)).congr_fun
  intro n
  change (((coeff n (C (c : ℤ)) : ℤ) : K) * z ^ n) = _
  rw [coeff_C]
  by_cases hn : n = 0 <;> simp [hn]

private theorem eval_x {K : Type*} [RCLike K] (z : K) : EvalAt X z z := by
  apply (hasSum_ite_eq 1 z).congr_fun
  intro n
  by_cases hn : n = 1 <;> simp [summand, coeff_X, hn]

private theorem eval_poly {K : Type*} [RCLike K] {ι : Type*} (P : MvPolynomial ι ℕ)
    {y : ι → PS} {v : ι → K} {z : K} (h : ∀ i, EvalAt (y i) z (v i)) :
    EvalAt (MvPolynomial.eval₂ (Nat.castRingHom PS) y P) z
      (MvPolynomial.eval₂ (Nat.castRingHom K) v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using eval_nat z a
  | add p q h₁ h₂ => simpa using eval_add h₁ h₂
  | mul_X p i ih => simpa using eval_mul ih (h i)

private theorem eval_system {K : Type*} [RCLike K] {ι : Type*}
    (P : ι → MvPolynomial (Option ι) ℕ) (y : ι → PS)
    (eqn :
      ∀ i, y i = X * MvPolynomial.eval₂ (Nat.castRingHom PS) (fun t => t.elim X y) (P i))
    {z : K} {v : ι → K} (he : ∀ i, EvalAt (y i) z (v i)) (i : ι) :
    v i = z * MvPolynomial.eval₂ (Nat.castRingHom K) (fun t => t.elim z v) (P i) := by
  have hx (t : Option ι) : EvalAt (t.elim X y) z (t.elim z v) := by
    cases t <;>
      first
      | apply eval_x
      | apply he
  have hh := eval_mul (eval_x (K := K) z) (eval_poly (P i) hx)
  rw [← eqn i] at hh
  exact (he i).unique hh

private noncomputable def normalized (p : PS) (ρ : ℝ) (z : ℂ) :=
  ∑' n, summand p ((ρ : ℂ) * z) n
private theorem circle_facts {p : PS} {ρ : ℝ} (hn : ∀ n, 0 ≤ summand p ρ n)
    (hs : Summable (summand p ρ)) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, EvalAt p ((ρ : ℂ) * z) (normalized p ρ z)) ∧
      ContinuousOn (normalized p ρ) (Metric.closedBall 0 1) ∧
        AnalyticOnNhd ℂ (normalized p ρ) (Metric.ball 0 1) ∧
          HasFPowerSeriesAt (normalized p ρ)
              (.ofScalars ℂ (fun n => ((summand (K := ℝ) p ρ n : ℝ) : ℂ))) 0 ∧
            normalized p ρ 1 = (∑' n, summand p ρ n : ℝ) := by
  have eq (z : ℂ) (n : ℕ) :
    summand p ((ρ : ℂ) * z) n = ((summand (K := ℝ) p ρ n : ℝ) : ℂ) * z ^ n := by
    simp [summand, mul_pow, mul_assoc]
  have hb (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) (n : ℕ) :
    ‖summand p ((ρ : ℂ) * z) n‖ ≤ summand p ρ n := by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    rw [eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn n)]
    exact mul_le_of_le_one_right (hn n) (pow_le_one₀ (norm_nonneg _) hz')
  have h₁ :
    HasFPowerSeriesOnBall (normalized p ρ)
      (.ofScalars ℂ (fun n => ((summand (K := ℝ) p ρ n : ℝ) : ℂ))) 0 1 := by
    refine ⟨?_, by norm_num, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable (r := (1 : ℝ≥0))
      simpa [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hn _)] using hs
    · intro z hz
      have hz' : z ∈ Metric.closedBall 0 1 :=
        Metric.ball_subset_closedBall
          (by simpa [← ENNReal.ofReal_one, Metric.eball_ofReal] using hz :
            z ∈ Metric.ball 0 1)
      have hns := hs.of_norm_bounded (fun n => hb z hz' n)
      have hseries :
        HasSum (fun n => ((summand p ρ n : ℝ) : ℂ) * z ^ n) (normalized p ρ z) :=
        hns.hasSum.congr_fun (fun n => (eq z n).symm)
      simpa [FormalMultilinearSeries.ofScalars, smul_eq_mul] using hseries
  refine
    ⟨fun z hz => (hs.of_norm_bounded (fun n => hb z hz n)).hasSum, ?_, ?_,
      h₁.hasFPowerSeriesAt, ?_⟩
  · apply continuousOn_tsum (fun n => ?_) hs (fun n z hz => hb z hz n)
    unfold summand
    fun_prop
  · intro z hz
    exact
      h₁.analyticAt_of_mem (by simpa [← ENNReal.ofReal_one, Metric.eball_ofReal] using hz)
  · change ∑' n, summand p ((ρ : ℂ) * 1) n = _
    calc
      _ = ∑' n, ((summand p ρ n : ℝ) : ℂ) := tsum_congr fun n => by rw [eq]; simp
      _ = _ := (Complex.ofReal_tsum (summand p ρ)).symm

end Series

-- Use three nonnegative differences of boundary-count series to put both diagram classes in
-- the same positive polynomial system.
namespace State

open Radius Filter Set PowerSeries
open scoped Topology
private abbrev PS :=
  PowerSeries ℤ
private noncomputable def r : Option ℕ → PS
  | none => Zigzag.ogf Zigzag.zcount
  | some k => Regular.seriesZ (Regular.Rn (k + 2))
private noncomputable def e : Option ℕ → PS
  | none => Zigzag.ogf Zigzag.ecount
  | some k => Regular.seriesZ (Regular.En (k + 2))
private noncomputable def d : Option ℕ → PS
  | none => Zigzag.ogf Zigzag.ccount
  | some k => Regular.seriesZ (Regular.Dn (k + 2))
private noncomputable def state (k : Option ℕ) : Fin 3 → PS :=
  ![r k - pref k X, e k - r k, d k - e k]
private noncomputable def P (k : Option ℕ) (i : Fin 3) : MvPolynomial (Option (Fin 3)) ℕ :=
  step k (MvPolynomial.X none) (MvPolynomial.X (some 0)) (MvPolynomial.X (some 1))
    (MvPolynomial.X (some 2)) i
private theorem evalP {A : Type*} [CommSemiring A] (k : Option ℕ) (x : A) (w : Fin 3 → A)
    (i : Fin 3) :
    MvPolynomial.eval₂ (Nat.castRingHom A) (fun j => j.elim x w) (P k i) =
      step k x (w 0) (w 1) (w 2) i :=
  by fin_cases i <;> cases k <;> simp [P, step, pref, joint, gap, idx]

private theorem state_formal (k : Option ℕ) (i : Fin 3) :
    state k i =
      X * MvPolynomial.eval₂ (Nat.castRingHom PS) (fun t => t.elim X (state k)) (P k i) := by
  rw [evalP]
  cases k with
  | none =>
    obtain ⟨hr, he, hd⟩ := Zigzag.zig_system
    fin_cases i <;> simp [state, r, e, d, step, pref, joint, gap, idx]
    · linear_combination hr
    · linear_combination he
    · linear_combination hd
  | some k =>
    obtain ⟨hr, he, hd⟩ := Regular.boundary_series (k + 2) (by omega)
    have hg := geom_sum_mul_neg (X : PS) (k + 1)
    have hk : k + 2 - 1 = k + 1 := by omega
    simp only [hk] at hr he hd
    fin_cases i <;> simp [state, r, e, d, step, joint, gap, pref, idx]
    · linear_combination hr - hg
    · linear_combination he
    · linear_combination hd

private noncomputable def atReal (k : Option ℕ) (x : ℝ) (i : Fin 3) :=
  ∑' n, Majorant.term (state k i) x n
private noncomputable def atDisk (k : Option ℕ) (ρ : ℝ) (z : ℂ) (i : Fin 3) :=
  Series.normalized (state k i) ρ z
private def Converges (k : Option ℕ) (x : ℝ) : Prop :=
  ∀ i, (∀ n, 0 ≤ Majorant.term (state k i) x n) ∧ Summable (Majorant.term (state k i) x)
private theorem sums_of_feasible (k : Option ℕ) {x : ℝ} (hx : 0 ≤ x) {w : Fin 3 → ℝ}
    (h : Feasible k x w) : Converges k x ∧ ∀ i, atReal k x i ≤ w i := by
  have hh :=
    Majorant.bounded_system (P k) (state k) (state_formal k) hx w h.1
      (fun i => by rw [evalP]; exact h.2 i)
  exact ⟨fun i => ⟨(hh i).1, (hh i).2.1⟩, fun i => (hh i).2.2⟩

private theorem fixed_real (k : Option ℕ) {x : ℝ} (hc : Converges k x) (i : Fin 3) :
    atReal k x i = x * step k x (atReal k x 0) (atReal k x 1) (atReal k x 2) i := by
  have h :=
    Series.eval_system (K := ℝ) (P k) (state k) (state_formal k) (z := x) (v := atReal k x)
      (fun i => (hc i).2.hasSum) i
  rwa [evalP] at h

private theorem circle_data (k : Option ℕ) {ρ : ℝ} (hc : Converges k ρ) (i : Fin 3) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        Series.EvalAt (state k i) ((ρ : ℂ) * z) (atDisk k ρ z i)) ∧
      ContinuousOn (fun z => atDisk k ρ z i) (Metric.closedBall 0 1) ∧
        AnalyticOnNhd ℂ (fun z => atDisk k ρ z i) (Metric.ball 0 1) ∧
          HasFPowerSeriesAt (fun z => atDisk k ρ z i)
              (.ofScalars ℂ (fun n => ((Majorant.term (state k i) ρ n : ℝ) : ℂ))) 0 ∧
            atDisk k ρ 1 i = (atReal k ρ i : ℂ) :=
  Series.circle_facts (p := state k i) (hc i).1 (hc i).2

private theorem fixed_disk (k : Option ℕ) {ρ : ℝ} (hc : Converges k ρ) {z : ℂ}
    (hz : z ∈ Metric.closedBall 0 1) (i : Fin 3) :
    atDisk k ρ z i =
      ((ρ : ℂ) * z) *
        step k ((ρ : ℂ) * z) (atDisk k ρ z 0) (atDisk k ρ z 1) (atDisk k ρ z 2) i := by
  simpa only [evalP] using
    Series.eval_system (P k) (state k) (state_formal k)
      (fun i => (circle_data k hc i).1 z hz) i

private theorem actual_max (k : Option ℕ) :
    ∃ ρ : ℝ,
      1 / 100 ≤ ρ ∧
        ρ < 1 ∧ Converges k ρ ∧ Feasible k ρ (atReal k ρ) ∧ ∀ x w, Feasible k x w → x ≤ ρ := by
  obtain ⟨ρ, hρ, h1, ⟨w, hw⟩, hma⟩ := feasible_max k
  have hc := (sums_of_feasible k (by linarith) hw).1
  exact
    ⟨ρ, hρ, h1, hc, ⟨fun i => tsum_nonneg (hc i).1, fun i => (fixed_real k hc i).ge⟩, hma⟩

private theorem actual_critical (k : Option ℕ) {ρ : ℝ} (hρ : 1 / 100 ≤ ρ)
    (hc : Converges k ρ) (hf : Feasible k ρ (atReal k ρ))
    (hm : ∀ x w, Feasible k x w → x ≤ ρ) :
    let a := atReal k ρ 0
    0 < a ∧ 0 < denK k ρ a ∧ 0 < denL k ρ a ∧ Phi k ρ a = a ∧ deriv (Phi k ρ) a = 1 := by
  let a := atReal k ρ 0
  have hpos : 0 < ρ := by linarith
  obtain ⟨ha, hK', _, _⟩ := feasible_bounds hρ hf
  have hK : 0 < denK k ρ a := sub_pos.mpr hK'
  have hL := denL_pos hpos.le ha.le hK
  have ⟨u, v⟩ := aux_of_fixed k hK.ne' hL.ne' (fixed_real k hc 1) (fixed_real k hc 2)
  have hfix : Phi k ρ a = a := by unfold Phi; rw [u, v]; exact (fixed_real k hc 0).symm
  refine ⟨ha, hK, hL, hfix, ?_⟩
  have hmin : IsLocalMin (fun t => Phi k ρ t - t) a := by
    have hden : Continuous (fun t => denK k ρ t) := by unfold denK; fun_prop
    filter_upwards [lt_mem_nhds ha, (hden.tendsto a).eventually_const_lt hK] with y hy hky
    have := scalar_min_at_max hpos hm hy.le hky
    change Phi k ρ a - a ≤ Phi k ρ y - y
    rw [hfix]; linarith
  have hd : DifferentiableAt ℝ (Phi k ρ) a := by
    have hKn := hK.ne'; have hLn := hL.ne'
    change DifferentiableAt ℝ (fun t => Phi k ρ t) a
    dsimp [Phi, step, auxV, auxU, denK, denL, pref] at hKn hLn ⊢
    fun_prop (disch := assumption)
  have he := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub (hasDerivAt_id a))
  linarith

end State

-- Sums, products and geometric series preserve coefficientwise domination, also after formal
-- differentiation.
namespace PositiveExpressions

open Filter
open scoped Topology

private inductive Expr where
  | num (n : ℕ)
  | x
  | y
  | plus (f g : Expr)
  | times (f g : Expr)
  | star (f : Expr)

private def val {A : Type*} [Field A] : Expr → A → A → A
  | .num n, _, _ => n
  | .x, x, _ => x
  | .y, _, y => y
  | .plus f g, x, y => val f x y + val g x y
  | .times f g, x, y => val f x y * val g x y
  | .star f, x, y => (1 - val f x y)⁻¹
private def Good {A : Type*} [Field A] : Expr → A → A → Prop
  | .plus f g, x, y | .times f g, x, y => Good f x y ∧ Good g x y
  | .star f, x, y => Good f x y ∧ 1 - val f x y ≠ 0
  | _, _, _ => True
private def Dom : Expr → ℝ → ℝ → Prop
  | .plus f g, x, y | .times f g, x, y => Dom f x y ∧ Dom g x y
  | .star f, x, y => Dom f x y ∧ val f x y < 1
  | _, _, _ => True
private def D (first : Bool) : Expr → Expr
  | .num _ => .num 0
  | .x => .num (if first then 1 else 0)
  | .y => .num (if first then 0 else 1)
  | .plus f g => .plus (D first f) (D first g)
  | .times f g => .plus (.times (D first f) g) (.times f (D first g))
  | .star f => .times (.times (.star f) (.star f)) (D first f)

private theorem dom_good (p : Expr) {r a : ℝ} (h : Dom p r a) : Good p r a := by
  induction p with
  | plus f g ih jh
  | times f g ih jh => exact ⟨ih h.1, jh h.2⟩
  | star f ih => exact ⟨ih h.1, (sub_pos.mpr h.2).ne'⟩
  | _ => trivial

private theorem D_dom (p : Expr) (b : Bool) {r a : ℝ} (h : Dom p r a) : Dom (D b p) r a := by
  induction p with
  | plus f g ih jh => exact ⟨ih h.1, jh h.2⟩
  | times f g ih jh => exact ⟨⟨ih h.1, h.2⟩, h.1, jh h.2⟩
  | star f ih => exact ⟨⟨h, h⟩, ih h.1⟩
  | _ => trivial

private theorem monotone_rect (p : Expr) {x r y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxr : x ≤ r) (hya : y ≤ a) (h : Dom p r a) :
    Dom p x y ∧ 0 ≤ val p x y ∧ val p x y ≤ val p r a := by
  induction p with
  | num c => exact ⟨trivial, Nat.cast_nonneg _, le_rfl⟩
  | x => exact ⟨trivial, hx, hxr⟩
  | y => exact ⟨trivial, hy, hya⟩
  | plus f g ih jh =>
    obtain ⟨hd, h₀, h₁⟩ := ih h.1
    obtain ⟨hd', h₀', h₁'⟩ := jh h.2
    exact ⟨⟨hd, hd'⟩, add_nonneg h₀ h₀', add_le_add h₁ h₁'⟩
  | times f g ih jh =>
    obtain ⟨hd, h₀, h₁⟩ := ih h.1
    obtain ⟨hd', h₀', h₁'⟩ := jh h.2
    exact ⟨⟨hd, hd'⟩, mul_nonneg h₀ h₀', mul_le_mul h₁ h₁' h₀' (h₀.trans h₁)⟩
  | star f ih =>
    obtain ⟨hd, h₀, h₁⟩ := ih h.1
    have hsmall := h₁.trans_lt h.2
    exact
      ⟨⟨hd, hsmall⟩, inv_nonneg.mpr (sub_nonneg.mpr hsmall.le),
        (inv_le_inv₀ (sub_pos.mpr hsmall) (sub_pos.mpr h.2)).mpr (sub_le_sub_left h₁ 1)⟩

private theorem complex_rect (p : Expr) {r a : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ a)
    (hd : Dom p r a) : Good p z w ∧ ‖val p z w‖ ≤ val p r a := by
  induction p with
  | num n => exact ⟨trivial, by simp [val]⟩
  | x => exact ⟨trivial, hz⟩
  | y => exact ⟨trivial, hw⟩
  | plus f g ih jh =>
    obtain ⟨h, hm⟩ := ih hd.1
    obtain ⟨h', hm'⟩ := jh hd.2
    exact ⟨⟨h, h'⟩, (norm_add_le ..).trans (add_le_add hm hm')⟩
  | times f g ih jh =>
    obtain ⟨h, hm⟩ := ih hd.1
    obtain ⟨h', hm'⟩ := jh hd.2
    exact
      ⟨⟨h, h'⟩,
        (norm_mul_le ..).trans
          (mul_le_mul hm hm' (norm_nonneg _) ((norm_nonneg _).trans hm))⟩
  | star f ih =>
    obtain ⟨h, hm⟩ := ih hd.1
    have hR : 1 - val f r a ≤ ‖1 - val f z w‖ := by
      have hh := norm_sub_norm_le (1 : ℂ) (val f z w)
      rw [norm_one] at hh
      linarith
    have hpos := (sub_pos.mpr hd.2).trans_le hR
    refine ⟨⟨h, norm_pos_iff.mp hpos⟩, ?_⟩
    simp only [val, norm_inv]
    exact (inv_le_inv₀ hpos (sub_pos.mpr hd.2)).mpr hR

private theorem analytic_val {K : Type*} [RCLike K] (p : Expr) {x y : K} (h : Good p x y) :
    AnalyticAt K (fun z : K × K => val p z.1 z.2) (x, y) := by
  induction p with
  | num n => exact analyticAt_const
  | x => exact (ContinuousLinearMap.fst K K K).analyticAt _
  | y => exact (ContinuousLinearMap.snd K K K).analyticAt _
  | plus f g ih jh => exact (ih h.1).add (jh h.2)
  | times f g ih jh => exact (ih h.1).mul (jh h.2)
  | star f ih => exact (analyticAt_const.sub (ih h.1)).inv h.2

private theorem derivatives {K : Type*} [RCLike K] (p : Expr) {x y : K} (h : Good p x y) :
    HasDerivAt (fun t => val p t y) (val (D true p) x y) x ∧
      HasDerivAt (val p x) (val (D false p) x y) y := by
  induction p with
  | num n =>
    simpa [D, val, id_def] using
      And.intro (hasDerivAt_const x (n : K)) (hasDerivAt_const y (n : K))
  | x => simpa [D, val] using And.intro (hasDerivAt_id' x) (hasDerivAt_const y x)
  | y => simpa [D, val] using And.intro (hasDerivAt_const x y) (hasDerivAt_id' y)
  | plus f g ih jh => exact ⟨(ih h.1).1.add (jh h.2).1, (ih h.1).2.add (jh h.2).2⟩
  | times f g ih jh =>
    exact
      ⟨((ih h.1).1.mul (jh h.2).1).congr_deriv (by dsimp [val, D]),
        ((ih h.1).2.mul (jh h.2).2).congr_deriv (by dsimp [val, D])⟩
  | star f ih =>
    obtain ⟨hx, hy⟩ := ih h.1
    constructor
    · apply ((hx.const_sub 1).inv h.2).congr_deriv
      dsimp [D, val]; field_simp [h.2]
    · apply ((hy.const_sub 1).inv h.2).congr_deriv
      dsimp [D, val]; field_simp [h.2]

end PositiveExpressions

-- Eliminate the two auxiliary states where the denominators are positive. An explicit
-- quadratic term gives strict convexity.
namespace Scalar

open Radius PositiveExpressions Set
local infixl:65 " ⊹ " => Expr.plus
local infixl:70 " ⊗ " => Expr.times
private def xp : ℕ → Expr
  | 0 => .num 1
  | n + 1 => xp n ⊗ .x
private def geom : ℕ → Expr
  | 0 => .num 1
  | n + 1 => geom n ⊹ xp (n + 1)
private theorem val_xp {A : Type*} [Field A] (n : ℕ) (x a : A) : val (xp n) x a = x ^ n :=
  by induction n <;> simp_all [xp, val, pow_succ]
private theorem val_geom {A : Type*} [Field A] (n : ℕ) (x a : A) :
    val (geom n) x a = ∑ i ∈ Finset.range (n + 1), x ^ i := by
  induction n <;> simp_all [geom, val, val_xp, Finset.sum_range_succ]
private theorem dom_xp (n : ℕ) (x a : ℝ) : Dom (xp n) x a := by
  induction n <;> simp_all [xp, Dom]
private theorem dom_geom (n : ℕ) (x a : ℝ) : Dom (geom n) x a := by
  induction n <;> simp_all [geom, dom_xp, Dom]
private theorem good_xp {A : Type*} [Field A] (n : ℕ) (x a : A) : Good (xp n) x a := by
  induction n <;> simp_all [xp, Good]
private theorem good_geom {A : Type*} [Field A] (n : ℕ) (x a : A) : Good (geom n) x a := by
  induction n <;> simp_all [geom, good_xp, Good]

private def remainder (k : Option ℕ) : Expr :=
  let s := geom (idx k)
  let j := Expr.num (joint k)
  let g := Expr.num (gap k)
  let h := g ⊹ .y
  let r := s ⊹ .y
  let u := .x ⊗ h ⊗ r ⊗ (.star (.x ⊗ (r ⊹ j ⊗ h)))
  let v := .x ⊗ ((h ⊹ u) ⊗ (r ⊹ u) ⊹ j ⊗ h ⊗ h) ⊗ (.star (.x ⊗ j ⊗ h))
  .x ⊗ .x ⊗ (g ⊗ r ⊹ .y ⊗ s ⊹ (u ⊹ v) ⊗ r ⊹ j ⊗ (h ⊹ u) ⊗ u)
private theorem cast_joint {A : Type*} [Semiring A] (k : Option ℕ) :
    ((joint k : ℕ) : A) = joint k := by cases k <;> simp [joint]
private theorem cast_gap {A : Type*} [Semiring A] (k : Option ℕ) :
    ((gap k : ℕ) : A) = gap k := by cases k <;> simp [gap]

private theorem Phi_expand {A : Type*} [Field A] (k : Option ℕ) (x a : A) :
    Phi k x a = x ^ (idx k + 1) + x * a + x ^ 2 * a ^ 2 + val (remainder k) x a := by
  simp only [Phi, step, remainder, val, val_geom, cast_joint, cast_gap, pref, auxU, auxV,
    denK, denL, div_eq_mul_inv, pow_succ, Matrix.cons_val_zero]
  ring
private theorem rest_dom {k : Option ℕ} {x a : ℝ} (hK : 0 < denK k x a)
    (hL : 0 < denL k x a) : Dom (remainder k) x a := by
  have h₁ := sub_pos.mp hK
  have h₂ := sub_pos.mp hL
  simpa [remainder, Dom, val, val_geom, dom_geom, cast_joint, cast_gap, pref,
    mul_assoc] using And.intro (And.intro h₁ h₂) h₁
private theorem rest_good {A : Type*} [Field A] {k : Option ℕ} {x a : A}
    (hK : denK k x a ≠ 0) (hL : denL k x a ≠ 0) : Good (remainder k) x a := by
  unfold denK pref at hK
  unfold denL at hL
  simp [remainder, Good, val, val_geom, good_geom, cast_joint, cast_gap, hK, hL]

private noncomputable def slope {A : Type*} [Field A] (k : Option ℕ) (x a : A) :=
  x + 2 * x ^ 2 * a + val (D false (remainder k)) x a
private noncomputable def curve {A : Type*} [Field A] (k : Option ℕ) (x a : A) :=
  2 * x ^ 2 + val (D false (D false (remainder k))) x a
private noncomputable def drift {A : Type*} [Field A] (k : Option ℕ) (x a : A) :=
  (idx k + 1 : ℕ) * x ^ (idx k) + a + 2 * x * a ^ 2 + val (D true (remainder k)) x a

private theorem phi_jet {A : Type*} [RCLike A] (k : Option ℕ) {x a : A}
    (hg : Good (remainder k) x a) :
    HasDerivAt (Phi k x) (slope k x a) a ∧
      HasDerivAt (fun z => Phi k z a) (drift k x a) x := by
  have h := derivatives (remainder k) hg
  constructor
  · simp_rw [funext (Phi_expand k x)]
    convert
          (((hasDerivAt_const a (x ^ (idx k + 1))).add ((hasDerivAt_id a).const_mul x)).add
                (((hasDerivAt_id a).pow 2).const_mul (x ^ 2))).add
            h.2 using
          1 <;>
        (try funext t) <;>
      simp [slope]
    ring
  · have he := funext (fun z => Phi_expand k z a)
    rw [he]
    convert
          (((((hasDerivAt_id x).pow (idx k + 1)).add ((hasDerivAt_id x).mul_const a)).add
                (((hasDerivAt_id x).pow 2).mul_const (a ^ 2))).add
            h.1) using
          1 <;>
        (try funext t) <;>
      simp [drift]

private theorem slope_jet {A : Type*} [RCLike A] (k : Option ℕ) {x a : A}
    (hg : Good (D false (remainder k)) x a) : HasDerivAt (slope k x) (curve k x a) a := by
  have h := (derivatives (D false (remainder k)) hg).2
  convert ((hasDerivAt_const a x).add ((hasDerivAt_id a).const_mul (2 * x ^ 2))).add h using
        1 <;>
      (try funext t) <;>
    simp [slope, curve]

private theorem factors_pos {k : Option ℕ} {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (hd : Dom (remainder k) x a) : 0 < drift k x a ∧ 0 < curve k x a := by
  have h₁ :=
    (monotone_rect (D true (remainder k)) hx.le ha le_rfl le_rfl (D_dom _ true hd)).2.1
  have h₂ :=
    (monotone_rect (D false (D false (remainder k))) hx.le ha le_rfl le_rfl
          (D_dom _ false (D_dom _ false hd))).2.1
  dsimp [drift, curve]
  constructor <;> positivity

private theorem strict_slope {k : Option ℕ} {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (hab : a < b) (hd : Dom (remainder k) x b) : slope k x a < slope k x b := by
  have h :=
    (monotone_rect (D false (remainder k)) hx.le ha le_rfl hab.le (D_dom _ false hd)).2.2
  unfold slope
  nlinarith [mul_pos (sq_pos_of_pos hx) (sub_pos.mpr hab)]

private theorem slope_complex {k : Option ℕ} {r a : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ r)
    (hw : ‖w‖ < a) (hr : 0 < r) (hd : Dom (remainder k) r a) :
    ‖slope k z w‖ < slope k r a := by
  have hlow := (monotone_rect (remainder k) hr.le (norm_nonneg w) le_rfl hw.le hd).1
  have hb := (complex_rect (D false (remainder k)) hz (le_refl ‖w‖) (D_dom _ false hlow)).2
  have h₁ : ‖2 * z ^ 2 * w‖ ≤ 2 * r ^ 2 * ‖w‖ := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]; gcongr
  exact
    ((norm_add_le ..).trans
          (add_le_add ((norm_add_le ..).trans (add_le_add hz h₁)) hb)).trans_lt
      (strict_slope hr (norm_nonneg w) hw hd)

end Scalar

-- The negative square-root branch is the one compatible with the real-part bound on the
-- counted series in the open disk.
namespace Match

open Chart Transfer Filter Set
open scoped Topology

private noncomputable abbrev vpoly {K : Type*} [RCLike K] (p : MvPolynomial (Fin 2) K)
    (x y : K) :=
  MvPolynomial.eval ![x, y] p
private theorem poly_jet {K : Type*} [RCLike K] (p : MvPolynomial (Fin 2) K) (x y : K) :
    HasDerivAt (fun t => vpoly p t y) (vpoly (MvPolynomial.pderiv 0 p) x y) x ∧
      HasDerivAt (fun t => vpoly p x t) (vpoly (MvPolynomial.pderiv 1 p) x y) y := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [vpoly, MvPolynomial.pderiv_C] using
      And.intro (hasDerivAt_const x c) (hasDerivAt_const y c)
  | add p q hp hq =>
    simpa [vpoly, Pi.add_def] using And.intro (hp.1.add hq.1) (hp.2.add hq.2)
  | mul_X p i hp =>
    fin_cases i
    · simpa [vpoly, Pi.mul_def, add_comm, mul_comm, MvPolynomial.pderiv_mul] using
        And.intro (hp.1.mul (hasDerivAt_id' x)) (hp.2.mul (hasDerivAt_const y x))
    · simpa [vpoly, Pi.mul_def, add_comm, mul_comm, MvPolynomial.pderiv_mul] using
        And.intro (hp.1.mul (hasDerivAt_const x y)) (hp.2.mul (hasDerivAt_id' y))

private theorem root_cone {z : ℂ} (hz : z ∈ Disk) : ‖rootFun z‖ ≤ 2 * (rootFun z).re := by
  let u := rootFun z
  have hp : 0 ≤ u.re := by
    simpa [u, rootFun, one_div, Complex.cpow_inv_two_re] using
      (Real.sqrt_nonneg ((‖1 - z‖ + (1 - z).re) / 2))
  have hRe : 0 < (1 - z).re := by
    have hn : ‖z‖ < 1 := by simpa [Disk] using hz
    simp only [Complex.sub_re, Complex.one_re]
    linarith [z.re_le_norm]
  have hsq : u.re * u.re - u.im * u.im = (1 - z).re := by
    simpa [pow_two, Complex.mul_re, u] using congrArg Complex.re (root_sq z)
  have hnorm := Complex.sq_norm u
  rw [Complex.normSq_apply] at hnorm
  change ‖u‖ ≤ 2 * u.re
  nlinarith [norm_nonneg u, sq_nonneg u.re]

attribute [local fun_prop] Chart.analytic_fst Chart.analytic_snd

set_option maxHeartbeats 2000000 in
-- Two implicit functions are elaborated with different orders of the complex coordinates.
private theorem match_at_one (p : Bivar) {ρ τ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hzero : ev p ρ τ = 0) (hdy : ev (dy p) ρ τ = 0) (hdx : ev (dx p) ρ τ ≠ 0)
    (hyy : ev (dy (dy p)) ρ τ ≠ 0)
    (hsq : (β : ℂ) ^ 2 * ev (dy (dy p)) ρ τ = 2 * ρ * ev (dx p) ρ τ) (F : ℂ → ℂ)
    (hlim : Tendsto F (𝓝[Disk] 1) (𝓝 (τ : ℂ)))
    (heq : ∀ z ∈ Disk, ev p ((ρ : ℂ) * z) (F z) = 0) (hub : ∀ z ∈ Disk, (F z).re ≤ τ) :
    ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H 0 ∧
        deriv H 0 = -(β : ℂ) ∧ ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Disk → F z = H (rootFun z) := by
  obtain ⟨H, J, c, hH, hJ, hH0, hroot, hex⟩ :=
    sqrt_chart (ρ : ℂ) (τ : ℂ) (β : ℂ) p hzero hdy hyy (by exact_mod_cast hβ.ne') hsq
  let err := fun u : ℂ => c * u + u ^ 2 * J u
  have hsmall : Tendsto err (𝓝 0) (𝓝 0) := by
    have he : ContinuousAt err 0 := by dsimp [err]; have := hJ.continuousAt; fun_prop
    simpa [err] using he.tendsto
  have hrepr (u : ℂ) : H u = (τ : ℂ) - β * u + u * err u := by rw [hex]; dsimp [err]; ring
  have deriv0 : deriv H 0 = -(β : ℂ) := by
    have hE : DifferentiableAt ℂ err 0 := by
      dsimp [err]
      have := hJ.differentiableAt
      fun_prop
    rw [funext hrepr]
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_sub, err]
  have ga : AnalyticAt ℂ (fun q : ℂ × ℂ => H q.2 - q.1) ((τ : ℂ), 0) := by
    have h' : AnalyticAt ℂ H (((τ : ℂ), (0 : ℂ)) : ℂ × ℂ).2 := hH
    fun_prop
  have gd : HasDerivAt (fun t : ℂ => H t - (τ : ℂ)) (-(β : ℂ)) 0 :=
    deriv0 ▸ hH.differentiableAt.hasDerivAt.sub_const _
  obtain ⟨I, hI, hI0, hInv, _⟩ :=
    implicit_branch ga gd (neg_ne_zero.mpr (by exact_mod_cast hβ.ne'))
  let U := fun z => I (F z)
  have hu0 : Tendsto U (𝓝[Disk] 1) (𝓝 0) := by
    rw [← hI0]
    exact hI.continuousAt.tendsto.comp hlim
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => ev p q.2 q.1) ((τ : ℂ), ρ) := by
    apply AnalyticAt.aeval_mvPolynomial (f := fun q : ℂ × ℂ => ![q.2, q.1])
    intro i
    fin_cases i
    · exact analytic_snd _
    · exact analytic_fst _
  obtain ⟨S, _, _, _, hunique⟩ := implicit_branch ha (poly_jet p (ρ : ℂ) (τ : ℂ)).1 hdx
  have ht : Tendsto (fun z : ℂ => (ρ : ℂ) * z) (𝓝[Disk] 1) (𝓝 (ρ : ℂ)) := by
    simpa [Pi.mul_def] using
      (continuousAt_const.mul continuousAt_id :
            ContinuousAt (fun z : ℂ => (ρ : ℂ) * z) 1).tendsto.mono_left
        nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => (ρ : ℂ) * (1 - U z ^ 2)) (𝓝[Disk] 1) (𝓝 (ρ : ℂ)) := by
    simpa using
      (tendsto_const_nhds (x := (ρ : ℂ))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub (hu0.pow 2))
  refine ⟨H, hH, deriv0, eventually_nhdsWithin_iff.mp ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlim.eventually hInv, hu0.eventually hroot,
    (hlim.prodMk_nhds ht).eventually hunique, (hlim.prodMk_nhds ht').eventually hunique,
    (hsmall.comp hu0).norm.eventually_lt_const
      (show ‖(0 : ℂ)‖ < β / 4 by simp; linarith)] with
    z hz hi hP h₁ h₂ he
  have hi' : H (U z) = F z := by simpa only [U, hH0, sub_self, sub_eq_zero] using hi
  have e₁ : S (F z) = (ρ : ℂ) * z := h₁.mp ((heq z hz).trans hzero.symm)
  have e₂ : S (F z) = (ρ : ℂ) * (1 - (U z) ^ 2) :=
    h₂.mp (by rw [← hi']; exact hP.trans hzero.symm)
  have w2 : (U z) ^ 2 = (rootFun z) ^ 2 := by
    rw [root_sq]
    have := mul_left_cancel₀ (show (ρ : ℂ) ≠ 0 by exact_mod_cast hρ.ne') (e₁.symm.trans e₂)
    linear_combination this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp w2 with h | h
  · simpa only [h] using hi'.symm
  · exfalso
    have hb := hub z hz
    have hm := root_cone hz
    have hn : rootFun z ≠ 0 := by
      intro H
      obtain rfl := (root_zero_iff z).mp H
      simp [Disk] at hz
    have hpn := norm_pos_iff.mpr hn
    have hrp := congrArg Complex.re (hrepr (U z))
    rw [hi', h] at hrp
    let E := -(rootFun z) * err (-(rootFun z))
    change (F z).re = (((τ : ℂ) - (β : ℂ) * -(rootFun z)) + E).re at hrp
    have hp : ((β : ℂ) * -(rootFun z)).re = -(β * (rootFun z).re) := by
      simp [Complex.mul_re]
    rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, hp] at hrp
    have hbnd := (abs_le.mp (Complex.abs_re_le_norm E)).1
    change -‖-(rootFun z) * err (-(rootFun z))‖ ≤ E.re at hbnd
    rw [norm_mul, norm_neg] at hbnd
    change ‖err (U z)‖ < β / 4 at he
    rw [h] at he
    nlinarith [mul_le_mul_of_nonneg_left hm hβ.le, mul_lt_mul_of_pos_left he hpn]

end Match

-- The strict boundary modulus makes the vertical derivative subcritical at every other
-- boundary point.
namespace BoundaryExtension

open Radius State Scalar PositiveExpressions Filter Set Finset PowerSeries
open scoped Topology
attribute [local fun_prop] Chart.analytic_fst Chart.analytic_snd

private theorem shifted_strict {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a) (k : ℕ)
    (h₀ : 0 < a k) (h₁ : 0 < a (k + 1)) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖∑' n, (a n : ℂ) * z ^ n‖ < ∑' n, a n := by
  let f := fun n => (a n : ℂ) * z ^ n
  have hnorm (n : ℕ) : ‖f n‖ = a n := by
    simp [f, hz, Real.norm_eq_abs, abs_of_nonneg (ha n)]
  have hf := ((funext hnorm).symm ▸ hs : Summable (fun n => ‖f n‖)).of_norm
  change ‖∑' n, f n‖ < _
  rw [← hf.sum_add_tsum_nat_add k, ← hs.sum_add_tsum_nat_add k]
  apply (norm_add_le ..).trans_lt (add_lt_add_of_le_of_lt ?_ ?_)
  · simpa only [hnorm] using norm_sum_le (range k) f
  · have eq (n : ℕ) : f (n + k) = z ^ k * ((a (n + k) : ℂ) * z ^ n) := by
      simp [f, pow_add]
      ring
    simp_rw [eq, tsum_mul_left, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact
      StrictSum.aperiodic_sum (fun n => ha (n + k)) ((summable_nat_add_iff k).mpr hs)
        (by simpa using h₀) (by simpa [add_comm] using h₁) hz hne

private theorem first_terms (k : Option ℕ) :
    ∃ j : ℕ, 0 < coeff j (state k 0) ∧ 0 < coeff (j + 1) (state k 0) := by
  cases k with
  | none =>
    refine ⟨1, ?_, ?_⟩
    · simpa [state, State.r, pref, idx, Zigzag.ogf, Zigzag.zcount_eq,
        PowerSeries.coeff_one] using (by decide : (0 : ℤ) < ArcDiagram.zigzagStackCount 1)
    · simpa [state, State.r, pref, idx, Zigzag.ogf, Zigzag.zcount_eq,
        PowerSeries.coeff_one] using (by decide : (0 : ℤ) < ArcDiagram.zigzagStackCount 2)
  | some
    k =>
    have h₁ := Regular.C_short (m := k + 2) (n := k + 1) 2 2 False (by omega)
    have h₂ := Regular.C_short (m := k + 2) (n := k + 2) 2 2 False le_rfl
    refine ⟨k + 1, ?_, ?_⟩ <;>
      simp [state, State.r, pref, idx, Regular.seriesZ, Regular.Rn, PowerSeries.coeff_X_pow,
        h₁, h₂, Finset.sum_ite_eq, show ¬k + 2 < k + 1 by omega]

private theorem strict_a (k : Option ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hc : Converges k ρ) {z : ℂ}
    (hz : ‖z‖ = 1) (hne : z ≠ 1) : ‖atDisk k ρ z 0‖ < atReal k ρ 0 := by
  obtain ⟨j, h₀, h₁⟩ := first_terms k
  have hh :=
    shifted_strict (hc 0).1 (hc 0).2 j (by unfold Majorant.term; positivity)
      (by unfold Majorant.term; positivity) hz hne
  simpa [atDisk, atReal, Series.normalized, Series.summand, Majorant.term, mul_pow,
    mul_assoc] using hh

private theorem disk_norm (k : Option ℕ) {ρ : ℝ} (hc : Converges k ρ) {z : ℂ}
    (hz : z ∈ Transfer.ClosedDisk) (i : Fin 3) : ‖atDisk k ρ z i‖ ≤ atReal k ρ i := by
  let p := state k i
  let f := Series.summand p ((ρ : ℂ) * z)
  have he (n : ℕ) : f n = ((Majorant.term p ρ n : ℝ) : ℂ) * z ^ n := by
    simp [f, Series.summand, Majorant.term, mul_pow, mul_assoc]
  have hb (n : ℕ) : ‖f n‖ ≤ Majorant.term p ρ n := by
    rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((hc i).1 n)]
    exact
      mul_le_of_le_one_right ((hc i).1 n)
        (pow_le_one₀ (norm_nonneg _) (by simpa [Transfer.ClosedDisk] using hz))
  have hsum := (hc i).2.of_nonneg_of_le (fun n => norm_nonneg (f n)) hb
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hb (hc i).2)

private theorem norm_pref (k : Option ℕ) {ρ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖pref k z‖ ≤ pref k ρ := by
  apply (norm_sum_le ..).trans
  exact sum_le_sum (fun i _ => by rw [norm_pow]; gcongr)
private theorem safe_den (k : Option ℕ) {ρ a : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ a)
    (hk : 0 < denK k ρ a) (hl : 0 < denL k ρ a) : denK k z w ≠ 0 ∧ denL k z w ≠ 0 := by
  have hg : ‖(gap k : ℂ)‖ = (gap k : ℝ) := by cases k <;> simp [gap]
  have hj : ‖(joint k : ℂ)‖ = (joint k : ℝ) := by cases k <;> simp [joint]
  have hJ : 0 ≤ (joint k : ℝ) := by rw [← hj]; positivity
  have hG := (norm_add_le (gap k : ℂ) w).trans (add_le_add hg.le hw)
  have hR := (norm_add_le (pref k z) w).trans (add_le_add (norm_pref k hz) hw)
  have hH : ‖(joint k : ℂ) * (gap k + w)‖ ≤ (joint k : ℝ) * (gap k + a) := by
    rw [norm_mul, hj]; gcongr
  have hK' : ‖z * (pref k z + w + joint k * (gap k + w))‖ < 1 := by
    rw [norm_mul]; apply lt_of_le_of_lt _ (sub_pos.mp hk)
    exact
      mul_le_mul hz ((norm_add_le ..).trans (add_le_add hR hH)) (norm_nonneg _)
        ((norm_nonneg _).trans hz)
  have hL' : ‖z * joint k * (gap k + w)‖ < 1 := by
    rw [mul_assoc, norm_mul]; apply lt_of_le_of_lt _ (sub_pos.mp hl)
    simpa [mul_assoc] using mul_le_mul hz hH (norm_nonneg _) ((norm_nonneg _).trans hz)
  constructor
  · intro h; have he := sub_eq_zero.mp h; rw [← he, norm_one] at hK'; exact lt_irrefl _ hK'
  · intro h; have he := sub_eq_zero.mp h; rw [← he, norm_one] at hL'; exact lt_irrefl _ hL'

private theorem disk_scalar (k : Option ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hc : Converges k ρ)
    (hk : 0 < denK k ρ (atReal k ρ 0)) (hl : 0 < denL k ρ (atReal k ρ 0)) {z : ℂ}
    (hz : z ∈ Transfer.ClosedDisk) :
    Phi k ((ρ : ℂ) * z) (atDisk k ρ z 0) = atDisk k ρ z 0 := by
  have hz' : ‖(ρ : ℂ) * z‖ ≤ ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (by simpa [Transfer.ClosedDisk] using hz)
  have ⟨hK, hL⟩ := safe_den k hz' (disk_norm k hc hz 0) hk hl
  have ⟨hu, hv⟩ := aux_of_fixed k hK hL (fixed_disk k hc hz 1) (fixed_disk k hc hz 2)
  unfold Phi
  rw [hu, hv]
  exact (fixed_disk k hc hz 0).symm

private noncomputable def F (k : Option ℕ) (ρ : ℝ) (z : ℂ) :=
  pref k ((ρ : ℂ) * z) + atDisk k ρ z 0
private theorem off_circle (k : Option ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hc : Converges k ρ)
    (hk : 0 < denK k ρ (atReal k ρ 0)) (hl : 0 < denL k ρ (atReal k ρ 0))
    (hslope : slope k ρ (atReal k ρ 0) = 1) {z : ℂ} (hz : z ∈ Transfer.ClosedDisk)
    (hne : z ≠ 1) : Transfer.ExtendsAt (F k ρ) z := by
  let A := fun w => atDisk k ρ w 0
  have H := circle_data k hc 0
  have hpref : AnalyticAt ℂ (fun w : ℂ => pref k ((ρ : ℂ) * w)) z := by
    unfold pref
    fun_prop
  by_cases hin : z ∈ Transfer.Disk
  · exact ⟨F k ρ, hpref.add (H.2.2.1 z hin), Eventually.of_forall fun _ _ => rfl⟩
  have hzn : ‖z‖ = 1 := by
    have := Metric.mem_closedBall.mp hz
    simp [Transfer.Disk] at hin
    simpa using le_antisymm (by simpa using this) hin
  have hx : ‖(ρ : ℂ) * z‖ = ρ := by simp [hzn, Real.norm_eq_abs, abs_of_pos hρ]
  have ha := strict_a k hρ hc hzn hne
  have Hdom := rest_dom hk hl
  have HG := (complex_rect (remainder k) hx.le ha.le Hdom).1
  have hd := (phi_jet k HG).1.sub (hasDerivAt_id (A z))
  have hlt := slope_complex hx.le ha hρ Hdom
  rw [hslope] at hlt
  have hnd : slope k ((ρ : ℂ) * z) (A z) - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, norm_one] at hlt; exact lt_irrefl _ hlt
  let Q := fun p : ℂ × ℂ => Phi k ((ρ : ℂ) * p.1) p.2 - p.2
  have Hq : AnalyticAt ℂ Q (z, A z) := by
    have Hexpr := analytic_val (remainder k) HG
    have hvar : AnalyticAt ℂ (fun p : ℂ × ℂ => ((ρ : ℂ) * p.1, p.2)) (z, A z) := by
      exact (analyticAt_const.mul (Chart.analytic_fst _)).prod (Chart.analytic_snd _)
    have Hval := Hexpr.comp (f := fun p : ℂ × ℂ => ((ρ : ℂ) * p.1, p.2)) hvar
    dsimp [Q]; simp_rw [Phi_expand]; fun_prop (disch := assumption)
  have hzero : Q (z, A z) = 0 := sub_eq_zero.mpr (disk_scalar k hρ hc hk hl hz)
  obtain ⟨g, hg, _, _, hiff⟩ := Chart.implicit_branch Hq hd hnd
  refine
    ⟨fun w => pref k ((ρ : ℂ) * w) + g w, hpref.add hg, eventually_nhdsWithin_iff.mp ?_⟩
  have hcA : Tendsto A (𝓝[Transfer.Disk] z) (𝓝 (A z)) :=
    (H.2.1 z hz).mono Metric.ball_subset_closedBall
  filter_upwards [(tendsto_id.mono_left nhdsWithin_le_nhds |>.prodMk_nhds hcA).eventually
      hiff,
    self_mem_nhdsWithin] with w hi hw
  have eq :=
    hi.mp
      ((sub_eq_zero.mpr
            (disk_scalar k hρ hc hk hl (Metric.ball_subset_closedBall hw))).trans
        hzero.symm)
  exact congrArg (fun b => pref k ((ρ : ℂ) * w) + b) eq.symm

end BoundaryExtension

-- Clearing the scalar denominators relates the real derivatives of the positive equation to
-- those of the cubic and quintic.
namespace Equation

open Radius Scalar PositiveExpressions Set Filter
open scoped Topology
private def poly {A : Type*} [CommRing A] : Option ℕ → A → A → A
  | none, x, y => x ^ 2 * (x - 1) * y ^ 3 + 2 * x * y ^ 2 - (x + 1) * y + 1
  | some k, x, y => Regular.regularPoly x (x ^ (k + 2)) y
private def fac {A : Type*} [CommRing A] (k : Option ℕ) (x a : A) :=
  (if k.isSome then (1 - x) ^ 4 * denL k x a else 1) * denK k x a ^ 2

private theorem cleared_reg {A : Type*} [Field A] (x s a : A) (K := 1 - x * (s + a + a))
    (L := 1 - x * a) (hK : K ≠ 0) (hL : L ≠ 0) (hKd : K = 1 - x * (s + a + a) := by rfl)
    (hLd : L = 1 - x * a := by rfl) :
    let r := s + a
    let u := x * a * r / K
    let v := x * ((a + u) * (r + u) + a ^ 2) / L
    Regular.regularPoly x (x - x * (1 - x) * s) r =
      (1 - x) ^ 4 * L * K ^ 2 * (1 + x * r + x ^ 2 * ((a + u + v) * r + (a + u) * u) - r) := by
  dsimp only
  field_simp [hK, hL]
  rw [hKd, hLd]
  unfold Regular.regularPoly
  ring
private theorem cleared_zig {A : Type*} [Field A] (x a : A) (K := 1 - x * (1 + a))
    (hK : K ≠ 0) (hKd : K = 1 - x * (1 + a) := by rfl) :
    let r := 1 + a
    let u := x * r * r / K
    let v := x * ((r + u) * (r + u))
    x ^ 2 * (x - 1) * r ^ 3 + 2 * x * r ^ 2 - (x + 1) * r + 1 =
      K ^ 2 * (x + x * a + x ^ 2 * ((r + u + v) * r) - a) := by
  dsimp only
  field_simp [hK]
  rw [hKd]
  ring

private theorem clear_identity {A : Type*} [Field A] (k : Option ℕ) (x a : A)
    (hK : denK k x a ≠ 0) (hL : denL k x a ≠ 0) :
    poly k x (pref k x + a) = fac k x a * (Phi k x a - a) := by
  cases k with
  |
    none =>
    have he :=
      cleared_zig x a (K := 1 - x * (1 + a)) (by simpa [denK, pref, idx, joint] using hK)
    simpa [Phi, fac, poly, step, denK, denL, auxU, auxV, idx, pref, joint, gap, mul_add,
      add_mul, pow_two, mul_assoc, add_assoc] using he
  | some k =>
    let s : A := pref (some k) x
    have hs := geom_sum_mul_neg x (k + 1)
    change s * (1 - x) = 1 - x ^ (k + 1) at hs
    have hpow : x ^ (k + 2) = x - x * (1 - x) * s := by
      rw [pow_succ]
      linear_combination x * hs
    have hr : 1 + x * (s + a) - (s + a) = x * (x ^ k + a) - a := by
      rw [pow_succ] at hs
      linear_combination -hs
    have hk' : 1 - x * (s + a + a) ≠ 0 := by simpa [denK, joint, gap, s] using hK
    have hl' : 1 - x * a ≠ 0 := by simpa [denL, joint, gap] using hL
    have he := cleared_reg x s a (K := 1 - x * (s + a + a)) (L := 1 - x * a) hk' hl'
    change Regular.regularPoly x (x ^ (k + 2)) (s + a) = _
    rw [hpow, he]
    dsimp [Phi, step, fac, auxU, auxV, denK, denL, idx, joint, gap, s] at hr ⊢
    simp only [zero_add, one_mul, mul_one]
    linear_combination
      (1 - x) ^ 4 * (1 - x * a) * (1 - x * (pref (some k) x + a + a)) ^ 2 * hr

private theorem fac_pos {k : Option ℕ} {x a : ℝ} (hx : x < 1) (hK : 0 < denK k x a)
    (hL : 0 < denL k x a) : 0 < fac k x a := by
  have h := sub_pos.mpr hx
  unfold fac
  split <;> positivity

private theorem hden_nhds {k : Option ℕ} {x a : ℝ} (hK : 0 < denK k x a)
    (hL : 0 < denL k x a) : ∀ᶠ t : ℝ in 𝓝 a, 0 < denK k x t ∧ 0 < denL k x t := by
  have hc : Continuous (denK k x) := by unfold denK; fun_prop
  have hd : Continuous (denL k x) := by unfold denL; fun_prop
  exact ((hc.tendsto a).eventually_const_lt hK).and ((hd.tendsto a).eventually_const_lt hL)

private theorem real_jets {k : Option ℕ} {x a : ℝ} (hK : 0 < denK k x a)
    (hL : 0 < denL k x a) (hfix : Phi k x a = a) :
    let y := pref k x + a
    deriv (poly k x) y = fac k x a * (slope k x a - 1) ∧
      (slope k x a = 1 →
        deriv (deriv (poly k x)) y = fac k x a * curve k x a ∧
          deriv (fun t => poly k t y) x = fac k x a * drift k x a) := by
  let y := pref k x + a
  let Q := fun t b : ℝ => fac k t b * (Phi k t b - b)
  have H (t b : ℝ) (hk : 0 < denK k t b) (hl : 0 < denL k t b) :
    HasDerivAt (Q t) (deriv (fac k t) b * (Phi k t b - b) + fac k t b * (slope k t b - 1))
      b := by
    have hf : DifferentiableAt ℝ (fac k t) b := by unfold fac denK denL; split <;> fun_prop
    exact hf.hasDerivAt.mul ((phi_jet k (rest_good hk.ne' hl.ne')).1.sub (hasDerivAt_id b))
  have rel : (fun t => poly k x (pref k x + t)) =ᶠ[𝓝 a] Q x := by
    filter_upwards [hden_nhds hK hL] with t h using clear_identity k x t h.1.ne' h.2.ne'
  have hp :
    (fun t => deriv (poly k x) (pref k x + t)) =ᶠ[𝓝 a] fun t =>
      deriv (fac k x) t * (Phi k x t - t) + fac k x t * (slope k x t - 1) := by
    filter_upwards [hden_nhds hK hL, rel.deriv] with t h ht
    rw [← (H x t h.1 h.2).deriv]
    simpa only [deriv_comp_const_add] using ht
  have hdy := hp.self_of_nhds
  dsimp only at hdy
  rw [hfix, sub_self, mul_zero, zero_add] at hdy
  refine ⟨hdy, fun hcrit => ?_⟩
  have hdom := rest_dom hK hL
  have hd := phi_jet k (dom_good _ hdom)
  have hc := slope_jet k (dom_good _ (D_dom _ false hdom))
  have hfa : AnalyticAt ℝ (fac k x) a := by unfold fac denK denL; split <;> fun_prop
  constructor
  · have HH :=
      ((hfa.deriv.differentiableAt.hasDerivAt).mul (hd.1.sub (hasDerivAt_id a))).add
        (hfa.differentiableAt.hasDerivAt.mul (hc.sub_const 1))
    have he := hp.deriv_eq.trans HH.deriv
    simpa [deriv_comp_const_add, hfix, hcrit, y] using he
  · let A' := fun t => y - pref k t
    have hbase : A' x = a := by dsimp [A', y]; ring
    have hS : DifferentiableAt ℝ A' x := by dsimp [A', pref]; fun_prop
    have hdens (f : Option ℕ → ℝ → ℝ → ℝ) (hf : Continuous (fun t => f k t (A' t)))
      (hpos : 0 < f k x a) : ∀ᶠ t in 𝓝 x, 0 < f k t (A' t) :=
      (hf.tendsto x).eventually_const_lt (hbase ▸ hpos)
    have rel' : (fun t => poly k t y) =ᶠ[𝓝 x] fun t => Q t (A' t) := by
      filter_upwards [hdens denK (by dsimp [denK, A', pref]; fun_prop) hK,
        hdens denL (by dsimp [denL, A', pref]; fun_prop) hL] with t hk hl
      simpa [A', Q] using clear_identity k t (A' t) hk.ne' hl.ne'
    have hPhi :
      HasDerivAt (fun t => Phi k t (A' t)) (drift k x a + slope k x a * deriv A' x) x := by
      have hdif : DifferentiableAt ℝ (fun p : ℝ × ℝ => Phi k p.1 p.2) (x, a) := by
        have hkn := hK.ne'; have hln := hL.ne'
        dsimp [Phi, step, auxV, auxU, denK, denL, pref] at hkn hln ⊢
        fun_prop (disch := assumption)
      have ha' := hdif.hasFDerivAt
      have hpath := (hasDerivAt_id x).prodMk hS.hasDerivAt
      have hs' : HasFDerivAt (fun p : ℝ × ℝ => Phi k p.1 p.2) _ (x, A' x) := hbase ▸ ha'
      have hh := hs'.comp_hasDerivAt x hpath
      apply hh.congr_deriv
      rw [show (1, deriv A' x) = (1, 0) + (deriv A' x) • ((0, 1) : ℝ × ℝ) by simp, map_add,
        map_smul]
      let T := fderiv ℝ (fun p : ℝ × ℝ => Phi k p.1 p.2) (x, a)
      have hdif' : HasFDerivAt (fun p : ℝ × ℝ => Phi k p.1 p.2) T (x, a) := ha'
      have hx' : HasDerivAt (fun t => Phi k t a) (T (1, 0)) x :=
        hdif'.comp_hasDerivAt (f := fun t : ℝ => (t, a)) x
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x a))
      have hy' : HasDerivAt (Phi k x) (T (0, 1)) a :=
        hdif'.comp_hasDerivAt (f := fun t : ℝ => (x, t)) a
          ((hasDerivAt_const a x).prodMk (hasDerivAt_id' a))
      rw [hbase]
      change T (1, 0) + deriv A' x • T (0, 1) = _
      rw [hx'.unique hd.2, hy'.unique hd.1, smul_eq_mul, mul_comm (deriv A' x)]
    have hFac : DifferentiableAt ℝ (fun t => fac k t (A' t)) x := by
      dsimp [fac, denK, denL, A', pref]; split <;> fun_prop
    have he := rel'.deriv_eq.trans ((hFac.hasDerivAt.mul (hPhi.sub hS.hasDerivAt)).deriv)
    simpa [Q, hbase, hfix, hcrit] using he

end Equation

-- A certified positive tangency identifies the counted value: a smaller fixed point would
-- contradict strict convexity.
namespace Numeric

open Radius State Scalar PositiveExpressions Equation Set Filter
open scoped Topology

private theorem tangent_unique {k : Option ℕ} {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (hab : a ≤ b) (hd : Dom (remainder k) x b) (hs : Scalar.slope k x b = 1)
    (hfa : Phi k x a = a) (hfb : Phi k x b = b) : a = b := by
  by_contra! h
  have hlt := lt_of_le_of_ne hab h
  have hjet (c : ℝ) (hc : c ∈ Icc a b) :=
    (phi_jet k
        (dom_good _ (monotone_rect (remainder k) hx.le (ha.trans hc.1) le_rfl hc.2 hd).1)).1
  obtain ⟨c, hc, hder⟩ :=
    exists_deriv_eq_slope (Phi k x) hlt
      (fun t ht => (hjet t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hjet t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hjet c ⟨hc.1.le, hc.2.le⟩).deriv, hfa, hfb,
    div_self (sub_ne_zero.mpr hlt.ne')] at hder
  have hh := strict_slope hx (ha.trans hc.1.le) hc.2 hd
  linarith

private theorem candidate {k : Option ℕ} {x y : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (ha : 0 < y - pref k x) (hK : 0 < denK k x (y - pref k x)) (hz : poly k x y = 0)
    (hy : deriv (poly k x) y = 0) :
    Converges k x ∧ atReal k x 0 = y - pref k x ∧ Scalar.slope k x (atReal k x 0) = 1 := by
  let a := y - pref k x
  have hL := denL_pos hx.le ha.le hK
  have hf := fac_pos hx1 hK hL
  have he : pref k x + a = y := by dsimp [a]; ring
  have hcl := clear_identity k x a hK.ne' hL.ne'
  rw [he, hz] at hcl
  have hfix := sub_eq_zero.mp ((mul_eq_zero.mp hcl.symm).resolve_left hf.ne')
  have hj := (real_jets hK hL hfix).1
  rw [he, hy] at hj
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hj.symm).resolve_left hf.ne')
  let w : Fin 3 → ℝ := ![a, auxU k x a, auxV k x a]
  have hw : Feasible k x w := feasible_of_scalar hx.le ha.le hK hfix.le
  obtain ⟨hc, hb⟩ := sums_of_feasible k hx.le hw
  have hle : atReal k x 0 ≤ a := hb 0
  have hnn : 0 ≤ atReal k x 0 := tsum_nonneg (hc 0).1
  have hjnn : 0 ≤ (joint k : ℝ) := by cases k <;> simp [joint]
  have hK' : 0 < denK k x (atReal k x 0) := by
    apply lt_of_lt_of_le hK
    unfold denK; gcongr
  have hL' := denL_pos hx.le hnn hK'
  have ⟨hu, hv⟩ := aux_of_fixed k hK'.ne' hL'.ne' (fixed_real k hc 1) (fixed_real k hc 2)
  have hfix' : Phi k x (atReal k x 0) = atReal k x 0 := by
    unfold Phi
    rw [hu, hv]
    exact (fixed_real k hc 0).symm
  have heq := tangent_unique hx hnn hle (rest_dom hK hL) hs hfix' hfix
  exact ⟨hc, heq, heq ▸ hs⟩

private noncomputable def Beta (k : Option ℕ) (x y : ℝ) :=
  Real.sqrt (2 * x * deriv (fun t => poly k t y) x / deriv (deriv (poly k x)) y)
private theorem normalized_gamma {k : Option ℕ} {x y : ℝ} (hx : 0 < x)
    (hdx : 0 < deriv (fun t => poly k t y) x) (hyy : 0 < deriv (deriv (poly k x)) y) :
    Beta k x y / (2 * Real.sqrt Real.pi) =
      Real.sqrt
        (x * deriv (fun t => poly k t y) x / (2 * Real.pi * deriv (deriv (poly k x)) y)) := by
  unfold Beta
  have h₁ : 0 ≤ 2 * x * deriv (fun t => poly k t y) x / deriv (deriv (poly k x)) y := by
    positivity
  have h₂ :
    0 ≤ x * deriv (fun t => poly k t y) x / (2 * Real.pi * deriv (deriv (poly k x)) y) := by
    positivity
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt h₁, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt h₂]
  ring

end Numeric

-- Combine the local and global analytic lemmas and undo normalization by the radius of
-- convergence.
namespace CoefficientAsymptotics

open State Radius Scalar Equation Match Chart BoundaryExtension Transfer
open Filter Asymptotics Set PowerSeries
open scoped Topology
private abbrev BV (A : Type*) [CommRing A] :=
  MvPolynomial (Fin 2) A
private noncomputable def pol {A : Type*} [CommRing A] (k : Option ℕ) : BV A :=
  poly k (MvPolynomial.X 0) (MvPolynomial.X 1)
private theorem eval_pol {A : Type*} [RCLike A] (k : Option ℕ) (x y : A) :
    vpoly (pol k) x y = poly k x y := by
  cases k <;> simp [poly, pol, Regular.regularPoly, vpoly]
private theorem map_pol (k : Option ℕ) :
    MvPolynomial.map Complex.ofRealHom (pol (A := ℝ) k) = pol (A := ℂ) k := by
  cases k <;> simp [poly, pol, Regular.regularPoly]
private theorem mapped (p : BV ℝ) (x y : ℝ) :
    ev (MvPolynomial.map Complex.ofRealHom p) (x : ℂ) (y : ℂ) = ((vpoly p x y : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ev, vpoly]
  | add f g hf hg =>
    simpa only [ev, vpoly, map_add, Complex.ofReal_add] using congrArg₂ (· + ·) hf hg
  | mul_X f i hf => fin_cases i <;> simp [ev, vpoly] at * <;> simp [hf]

private theorem eval_ders (k : Option ℕ) (x y : ℝ) :
    ev (dx (pol k)) x y = ((deriv (fun t => poly k t y) x : ℝ) : ℂ) ∧
      ev (dy (pol k)) x y = ((deriv (poly k x) y : ℝ) : ℂ) ∧
        ev (dy (dy (pol k))) x y = ((deriv (deriv (poly k x)) y : ℝ) : ℂ) := by
  let p := pol (A := ℝ) k
  have d0 := (poly_jet p x y).1.deriv
  have d1 (z : ℝ) := (poly_jet p x z).2.deriv
  simp only [p, eval_pol] at d0 d1
  have d2 := (poly_jet (MvPolynomial.pderiv 1 p) x y).2.deriv
  have hh : deriv (poly k x) = fun z => vpoly (MvPolynomial.pderiv 1 p) x z := funext d1
  rw [d0, hh, d2]
  rw [← map_pol]
  simp only [dx, dy, MvPolynomial.pderiv_map, mapped, p, and_self]

private theorem eventual_coeff (k : Option ℕ) :
    ∀ᶠ n : ℕ in atTop, coeff n (state k 0) = coeff n (State.r k) := by
  filter_upwards [eventually_ge_atTop (idx k + 1)] with n hn
  simp [state, pref, PowerSeries.coeff_X_pow, Finset.sum_ite_eq, not_lt.mpr hn]

private theorem counted_asym (k : Option ℕ) {ρ y : ℝ} (hr : 0 < ρ)
    (hc : Converges k ρ) (hy : pref k ρ + atReal k ρ 0 = y)
    (hK : 0 < denK k ρ (atReal k ρ 0)) (hL : 0 < denL k ρ (atReal k ρ 0))
    (hsl : Scalar.slope k ρ (atReal k ρ 0) = 1)
    (hzero : poly k ρ y = 0) (hdy : deriv (poly k ρ) y = 0)
    (hx : 0 < deriv (fun t => poly k t y) ρ) (hyy : 0 < deriv (deriv (poly k ρ)) y) :
    let β := Real.sqrt (2*ρ*(deriv (fun t => poly k t y) ρ)/deriv (deriv (poly k ρ)) y)
    (fun n : ℕ => ((coeff n (State.r k) : ℤ) : ℝ)) ~[atTop]
      (fun n => β/(2*Real.sqrt Real.pi) * (1/ρ)^n * (n:ℝ)^(-(3/2:ℝ))) := by
  let β := Real.sqrt (2*ρ*(deriv (fun t => poly k t y) ρ)/deriv (deriv (poly k ρ)) y)
  have hβ : 0 < β := by dsimp [β]; positivity
  let γ := β/(2*Real.sqrt Real.pi)
  have hγ : 0<γ := by dsimp [γ]; positivity
  let A := fun z => atDisk k ρ z 0
  have hD := circle_data k hc 0
  have hP : Continuous (fun z : ℂ => pref k ((ρ:ℂ)*z)) := by unfold pref; fun_prop
  have hp_cast (x : ℝ) : pref k (x:ℂ) = ((pref k x : ℝ):ℂ) := by simp [pref]
  have hlim : Tendsto (F k ρ) (𝓝[Disk] 1) (𝓝 (y:ℂ)) := by
    have hh : ContinuousOn (F k ρ) ClosedDisk := hP.continuousOn.add hD.2.1
    have eq : F k ρ 1 = (y:ℂ) := by simp [F,hD.2.2.2.2,hp_cast,←hy]
    rw [←eq]
    exact (hh 1 (by simp [ClosedDisk])).mono Metric.ball_subset_closedBall
  have hFroot (z : ℂ) (hz : z ∈ Disk) : ev (pol k) ((ρ:ℂ)*z) (F k ρ z) = 0 := by
    have hz' : ‖(ρ:ℂ)*z‖ ≤ ρ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le
        (by simpa using (Metric.ball_subset_closedBall hz : z ∈ ClosedDisk))
    have hw := Metric.ball_subset_closedBall hz
    have ⟨hk,hl⟩ := safe_den k hz' (disk_norm k hc hw 0) hK hL
    change vpoly (pol k) _ _ = _
    rw [eval_pol,F,clear_identity k _ _ hk hl,disk_scalar k hr hc hK hL hw,sub_self,mul_zero]
  have hbound (z : ℂ) (hz : z ∈ Disk) : (F k ρ z).re ≤ y := by
    have hz' : ‖(ρ:ℂ)*z‖ ≤ ρ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le
        (by simpa using (Metric.ball_subset_closedBall hz : z ∈ ClosedDisk))
    rw [←hy]
    exact (F k ρ z).re_le_norm.trans ((norm_add_le ..).trans
      (add_le_add (norm_pref k hz') (disk_norm k hc (Metric.ball_subset_closedBall hz) 0)))
  obtain ⟨dx',dy',dyy'⟩ := eval_ders k ρ y
  have h₀ : ev (pol k) ρ y = 0 := by rw [←map_pol,mapped,eval_pol,hzero]; simp
  have hs : β^2 * deriv (deriv (poly k ρ)) y = 2*ρ*deriv (fun t => poly k t y) ρ := by
    dsimp [β]; rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hyy.ne']
  obtain ⟨H,hH,hder,hnear⟩ := match_at_one (pol k) hr hβ h₀ (by rw [dy',hdy]; simp)
    (by rw [dx']; exact_mod_cast hx.ne') (by rw [dyy']; exact_mod_cast hyy.ne')
    (by rw [dx',dyy']; exact_mod_cast hs) (F k ρ) hlim hFroot hbound
  let W := fun u : ℂ => H u - pref k ((ρ:ℂ)*(1-u^2))
  have hPW : AnalyticAt ℂ (fun u : ℂ => pref k ((ρ:ℂ)*(1-u^2))) 0 := by unfold pref; fun_prop
  have hW : AnalyticAt ℂ W 0 := hH.sub hPW
  have hWd : deriv W 0 = -(β:ℂ) := by
    have h0 : HasDerivAt (fun u : ℂ => (ρ:ℂ)*(1-u^2)) 0 0 := by
      simpa using ((((hasDerivAt_id' (0:ℂ)).fun_pow 2).const_sub 1).const_mul (ρ:ℂ))
    have hsub : DifferentiableAt ℂ (pref k) ((ρ:ℂ)*(1-0^2)) := by unfold pref; fun_prop
    have hh := hsub.hasDerivAt.comp 0 h0
    simpa [W,Pi.sub_def,Function.comp_def,hder] using (hH.differentiableAt.hasDerivAt.sub hh).deriv
  have nearW : ∀ᶠ z in 𝓝 (1:ℂ), z ∈ Disk → A z=W (rootFun z) := by
    filter_upwards [hnear] with z hz hin
    have he := hz hin
    dsimp [A,W,F] at he ⊢
    rw [root_sq,sub_sub_cancel,←he]; ring
  have off (z : ℂ) (hz : z ∈ ClosedDisk) (hne : z≠1) : ExtendsAt A z := by
    obtain ⟨G,hG,he⟩ := off_circle k hr hc hK hL hsl hz hne
    have hPa : AnalyticAt ℂ (fun w : ℂ => pref k ((ρ:ℂ)*w)) z := by unfold pref; fun_prop
    refine ⟨fun w => G w-pref k ((ρ:ℂ)*w),hG.sub hPa,?_⟩
    filter_upwards [he] with w hw hin
    have e := hw hin
    dsimp [F] at e
    rw [←e]; dsimp [A]; ring
  have ht := square_root_transfer A W hW nearW off
  rw [hWd,neg_neg] at ht
  have he := coeff_scalars hD.2.2.2.1
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hreal' : Tendsto (fun n => Majorant.term (state k 0) ρ n * (n:ℝ)^(3/2:ℝ)) atTop (𝓝 γ) := by
    simpa [A,Function.comp_def,he,γ,←Complex.ofReal_mul,←Complex.ofReal_div] using hreal
  apply isEquivalent_of_tendsto_one
  have hz := hreal'.div_const γ
  rw [div_self hγ.ne'] at hz
  apply hz.congr'
  filter_upwards [eventually_ge_atTop 1,eventual_coeff k] with n hn htail
  rw [Majorant.term,htail]
  change _ = ((coeff n (State.r k):ℤ):ℝ)/(γ*(1/ρ)^n*(n:ℝ)^(-(3/2:ℝ)))
  rw [Real.rpow_neg (Nat.cast_nonneg _),one_div,inv_pow]
  field_simp

end CoefficientAsymptotics

-- Specialize the critical-point bounds and translate the power-series coefficients back to the
-- diagram counts.
namespace StackAsymptotics

open ArcDiagram Filter Asymptotics PowerSeries
open State Radius Scalar Equation Numeric CoefficientAsymptotics
open scoped Topology
private def count : Option ℕ → ℕ → ℕ
  | none => zigzagStackCount
  | some k => linearStackCount (k + 2)
private theorem coeff_r (k : Option ℕ) (n : ℕ) : coeff n (State.r k) = (count k n : ℤ) := by
  cases k <;>
    simp [State.r, Zigzag.ogf, Zigzag.zcount_eq, Regular.seriesZ, Regular.Rn_provider,
      count]
private abbrev Asym (k : Option ℕ) (γ ω : ℝ) := (fun n : ℕ => (count k n : ℝ)) ~[atTop]
  (fun n => γ * ω^n * (n:ℝ)^(-(3/2:ℝ)))
private theorem all_asym (k : Option ℕ) : ∃ γ ω : ℝ, Asym k γ ω := by
  obtain ⟨x,hx,hx1,hc,hF,hm⟩ := actual_max k
  have hpos : 0<x := by linarith
  obtain ⟨ha,hK,hL,hfix,hd⟩ := actual_critical k hx hc hF hm
  let a := atReal k x 0
  let y := pref k x+a
  have hsl : Scalar.slope k x a=1 := ((phi_jet k (rest_good hK.ne' hL.ne')).1.deriv.symm).trans hd
  obtain ⟨hdy,hders⟩ := real_jets hK hL hfix
  obtain ⟨hyy,hdx⟩ := hders hsl
  have hfac := fac_pos hx1 hK hL
  obtain ⟨h₁,h₂⟩ := factors_pos hpos ha.le (rest_dom hK hL)
  have hc₀ : poly k x y = 0 := by
    rw [show y = pref k x + a from rfl, clear_identity k x a hK.ne' hL.ne', hfix, sub_self,
      mul_zero]
  change deriv (poly k x) y = fac k x a*(Scalar.slope k x a-1) at hdy
  rw [hsl,sub_self,mul_zero] at hdy
  have ht := counted_asym k hpos hc (y:=y) rfl hK hL hsl hc₀
    hdy (hdx ▸ mul_pos hfac h₁) (hyy ▸ mul_pos hfac h₂)
  refine ⟨Beta k x y/(2*Real.sqrt Real.pi),1/x,?_⟩
  simpa only [Asym,Beta,coeff_r,Int.cast_natCast] using ht

private theorem counted_candidate {k : Option ℕ} {x y : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (ha : 0 < y - pref k x) (hK : 0 < denK k x (y - pref k x)) (hzero : poly k x y = 0)
    (hdy : deriv (poly k x) y = 0) (hdx : 0 < deriv (fun t => poly k t y) x)
    (hyy : 0 < deriv (deriv (poly k x)) y) :
    Asym k
      (Real.sqrt
        (x * deriv (fun t => poly k t y) x / (2 * Real.pi * deriv (deriv (poly k x)) y)))
      (1 / x) := by
  obtain ⟨hc, he, hd⟩ := candidate hx hx1 ha hK hzero hdy
  have hk : 0 < denK k x (atReal k x 0) := he ▸ hK
  have hl := denL_pos hx.le ha.le hK
  have ht :=
    counted_asym k hx hc (by rw [he]; ring : pref k x + atReal k x 0 = y) hk (he ▸ hl) hd
      hzero hdy hdx hyy
  simpa only [Asym, Beta, coeff_r, Int.cast_natCast, ← normalized_gamma hx hdx hyy] using ht

private theorem zig_asym : ∃ γ ω : ℝ, |ω - 4.6107186| ≤ 5 / 10 ^ 8 ∧ Asym none γ ω := by
  obtain ⟨x,y,⟨hx,hxu⟩,⟨hy,hyu⟩,h0,h1,h2,h3,hw,_⟩ := ZigzagConstants.local_critical_constants
  have ha : 0 < y - pref none x := by simp [pref,idx]; linarith
  have hk : 0 < denK none x (y-pref none x) := by
    simp [denK,joint,pref,idx]
    nlinarith [mul_pos (sub_pos.mpr hyu) hx]
  have hf := counted_candidate (k:=none) hx (by linarith) ha hk h0 h1 h2 h3
  exact ⟨_,_,hw.trans (by norm_num),hf⟩

private theorem two_asym : ∃ γ ω : ℝ,
    |γ - 0.250536155| ≤ 5 / 10 ^ 10 ∧
    |ω - 4.1012475| ≤ 5 / 10 ^ 8 ∧ Asym (some 0) γ ω := by
  obtain ⟨x,y,⟨hx,hxu⟩,⟨hy,hyu⟩,h0,h1,h2,h3,hw,hg⟩ := TwoRegularConstants.local_critical_constants
  have ha : 0 < y - pref (some 0) x := by simp [pref,idx]; linarith
  have hk : 0 < denK (some 0) x (y-pref (some 0) x) := by
    simp [denK,joint,gap,pref,idx]
    nlinarith [mul_pos (sub_pos.mpr hyu) hx]
  have hf := counted_candidate (k := some 0) hx (by linarith) ha hk h0 h1 h2 h3
  exact ⟨_,_,hg.trans (by norm_num),hw.trans (by norm_num),hf⟩

private theorem three_asym : ∃ γ ω : ℝ,
    |γ - 0.19005341| ≤ 5 / 10 ^ 9 ∧
    |ω - 3.5271506| ≤ 5 / 10 ^ 8 ∧ Asym (some 1) γ ω := by
  obtain ⟨x,y,⟨hx,hxu⟩,⟨hy,hyu⟩,h0,h1,h2,h3,hw,hg⟩ := ThreeRegularConstants.local_critical_constants
  have ha : 0 < y - pref (some 1) x := by simp [pref,idx,Finset.sum_range_succ]; linarith
  have hk : 0 < denK (some 1) x (y-pref (some 1) x) := by
    simp [denK,joint,gap,pref,idx,Finset.sum_range_succ]
    nlinarith [mul_pos (sub_pos.mpr hyu) hx,sq_nonneg x]
  have hf := counted_candidate (k := some 1) hx (by linarith) ha hk h0 h1 h2 h3
  exact ⟨_,_,hg.trans (by norm_num),hw.trans (by norm_num),hf⟩

end StackAsymptotics

open ArcDiagram Asymptotics Filter

/-- **Generating function of `m`-regular linear stacks** (Chen, Guo, Sun and Wang,
*J. Comput. Biol.* 21(12) (2014) 915–935; in arXiv:1406.0947, Theorems 2.1 and 2.2, Section 3
with (3.1) and Theorem 3.1, relation (1.5), Theorem 1.5 and the asymptotic formulas after it, of
which the one for $m = 2$, (1.4), is due to Müller and Nebel, *J. Comput. Biol.* 22(7) (2015)
619–648). Let $Z(x) = \sum_n z(n) x^n$, $Z_m(x) = \sum_n z_m(n) x^n$ and
$R_m(x) = \sum_n r_m(n) x^n$ in $\mathbb Z[[x]]$, where $z(n)$, $z_m(n)$ and $r_m(n)$ count the
zigzag stacks, the $m$-reduced zigzag stacks and the $m$-regular linear stacks on $[n]$, so that
$z(0) = z_m(0) = r_m(0) = 1$. Decimal constants are rounded to the places shown.

1. (Zigzag stacks.) $x^2 (x - 1) Z^3 + 2 x Z^2 - (x + 1) Z + 1 = 0$, and
$z(n) \sim \gamma\, \omega^n n^{-3/2}$ for some constant $\gamma$, where $\omega = 4.6107186$.
2. (Reduction.) For every $m \ge 2$ and $n$, the reduction $\theta_m$ (`ArcDiagram.reduce`),
which replaces each arc $(i, j)$ by $(i, j - m + 1)$, is a bijection from the $m$-regular linear
stacks on $[n + m - 1]$ onto the $m$-reduced zigzag stacks on $[n]$; hence
$z_m(n) = r_m(n + m - 1)$ and $R_m(x) = 1 + x + \dots + x^{m-2} + x^{m-1} Z_m(x)$.
3. (Main equation.) For every $m \ge 2$, $\sum_{j=0}^{5} c_j(x) R_m^j = 0$, where
$c_0 = (x - 1)(x^m - 1)^3$,
$c_1 = (x^m - 1)^2 (x^{2m+1} - 2x^{m+2} - x^{m+1} + x^m - 3x^3 + 8x^2 - 3x - 1)$,
$c_2 = -x (x - 1)(x^m - 1)(5x^{2m+1} - 6x^{m+2} - 9x^{m+1} + 5x^m - 3x^3 + 12x^2 + x - 5)$,
$c_3 = x^2 (x - 1)^2 (x^m - 1)(11x^{m+1} - 8x^2 - 11x + 8)$,
$c_4 = x^3 (x - 1)^3 (-11x^{m+1} + 4x^2 + 11x - 4)$ and $c_5 = 4x^5 (x - 1)^4$.
4. (Asymptotics.) For every $m \ge 2$, $r_m(n) \sim \gamma_m\, \omega_m^n n^{-3/2}$ for some
constants $\gamma_m$ and $\omega_m$; $r_2(n) \sim 0.250536155 \times 4.1012475^n n^{-3/2}$ and
$r_3(n) \sim 0.19005341 \times 3.5271506^n n^{-3/2}$. -/
public theorem linearStack_generatingFunction :
    let X : PowerSeries ℤ := PowerSeries.X
    let Z : PowerSeries ℤ := PowerSeries.mk fun n => (zigzagStackCount n : ℤ)
    let Zm : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => (reducedZigzagStackCount m n : ℤ)
    let R : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => (linearStackCount m n : ℤ)
    (X ^ 2 * (X - 1) * Z ^ 3 + 2 * X * Z ^ 2 - (X + 1) * Z + 1 = 0 ∧
      ∃ γ ω : ℝ, |ω - 4.6107186| ≤ 5 / 10 ^ 8 ∧ (fun n : ℕ => (zigzagStackCount n : ℝ)) ~[atTop]
        fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (∀ m n, 2 ≤ m → Set.BijOn (reduce m)
      {D | IsStack (n + m - 1) D ∧ IsMRegular m D ∧ IsLinear (n + m - 1) D}
      {D | IsReducedZigzagStack m n D}) ∧
    (∀ m n, 2 ≤ m → reducedZigzagStackCount m n = linearStackCount m (n + m - 1)) ∧
    (∀ m, 2 ≤ m → R m = ∑ i ∈ Finset.range (m - 1), X ^ i + X ^ (m - 1) * Zm m) ∧
    (∀ m, 2 ≤ m →
      (X - 1) * (X ^ m - 1) ^ 3 +
        (X ^ m - 1) ^ 2 * (X ^ (2 * m + 1) - 2 * X ^ (m + 2) - X ^ (m + 1) + X ^ m -
          3 * X ^ 3 + 8 * X ^ 2 - 3 * X - 1) * R m -
        X * (X - 1) * (X ^ m - 1) * (5 * X ^ (2 * m + 1) - 6 * X ^ (m + 2) - 9 * X ^ (m + 1) +
          5 * X ^ m - 3 * X ^ 3 + 12 * X ^ 2 + X - 5) * R m ^ 2 +
        X ^ 2 * (X - 1) ^ 2 * (X ^ m - 1) * (11 * X ^ (m + 1) - 8 * X ^ 2 - 11 * X + 8) *
          R m ^ 3 +
        X ^ 3 * (X - 1) ^ 3 * (-11 * X ^ (m + 1) + 4 * X ^ 2 + 11 * X - 4) * R m ^ 4 +
        4 * X ^ 5 * (X - 1) ^ 4 * R m ^ 5 = 0) ∧
    (∀ m, 2 ≤ m → ∃ γ ω : ℝ, (fun n : ℕ => (linearStackCount m n : ℝ)) ~[atTop]
      fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (∃ γ ω : ℝ, |γ - 0.250536155| ≤ 5 / 10 ^ 10 ∧ |ω - 4.1012475| ≤ 5 / 10 ^ 8 ∧
      (fun n : ℕ => (linearStackCount 2 n : ℝ)) ~[atTop]
        fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    ∃ γ ω : ℝ, |γ - 0.19005341| ≤ 5 / 10 ^ 9 ∧ |ω - 3.5271506| ≤ 5 / 10 ^ 8 ∧
      (fun n : ℕ => (linearStackCount 3 n : ℝ)) ~[atTop]
        fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine ⟨⟨Zigzag.count_cubic, StackAsymptotics.zig_asym⟩, Reduction.reduction_bij,
    Reduction.reduced_count, Reduction.reduction_series, Regular.count_quintic, ?_,
    StackAsymptotics.two_asym, StackAsymptotics.three_asym⟩
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [StackAsymptotics.Asym, StackAsymptotics.count, Nat.add_comm 2 k] using
    StackAsymptotics.all_asym (some k)

end WantedExt.Combinatorics.Enumerative.LinearStacksWanted
