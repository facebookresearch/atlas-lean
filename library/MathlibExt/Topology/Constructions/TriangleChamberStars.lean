/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.TriangleChamberQuotient
public import MathlibExt.Topology.Constructions.TriangleSectorTours
public import MathlibExt.Topology.Constructions.TriangleSectorAngles

/-! # The cap around a marked vertex of a chamber surface -/

public noncomputable section
open Convexity Set Function Topology
open scoped unitInterval
namespace TriangleSurface

-- Three weights indexed by the marked corner and the two ends of its link interval.
def triple (p : Equiv.Perm (Fin 3)) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm (fun i ↦ ![a, b, c] (p.symm i))
  nonneg i := by
    change 0 ≤ ![a, b, c] (p.symm i); generalize p.symm i = j; fin_cases j <;> assumption
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; change (∑ i, ![a, b, c] (p.symm i)) = 1
              rw [Equiv.sum_comp]; simpa [Fin.sum_univ_three] using hs

lemma triple_apply (p : Equiv.Perm (Fin 3)) (a b c : ℝ) (ha hb hc hs) (i : Fin 3) :
    (triple p a b c ha hb hc hs).weights (p i) = ![a, b, c] i := by
  change ![a, b, c] (p.symm (p i)) = _; rw [p.symm_apply_apply]

def capWeights (p : Equiv.Perm (Fin 3)) (r t : I) : StdSimplex ℝ (Fin 3) :=
  triple p (1 - 3 / 4 * r.val) (3 / 4 * r.val * (1 - t.val)) (3 / 4 * r.val * t.val)
    (by linarith [r.2.2]) (by positivity [r.2.1, sub_nonneg.mpr t.2.2])
    (by positivity [r.2.1, t.2.1]) (by ring)

lemma cap_apply (p : Equiv.Perm (Fin 3)) (r t : I) (i : Fin 3) :
    (capWeights p r t).weights (p i) =
      ![1 - 3 / 4 * r.val, 3 / 4 * r.val * (1 - t.val), 3 / 4 * r.val * t.val] i :=
  triple_apply ..

lemma cap_continuous (p : Equiv.Perm (Fin 3)) :
    Continuous (fun a : I × I ↦ capWeights p a.1 a.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff.mpr
  apply continuous_pi; intro j; obtain ⟨i, rfl⟩ := p.surjective j
  change Continuous (fun a : I × I ↦ (capWeights p a.1 a.2).weights (p i))
  simp only [cap_apply]; fin_cases i <;> dsimp <;> fun_prop

lemma cap_onto (p : Equiv.Perm (Fin 3)) (w : StdSimplex ℝ (Fin 3)) (h : 1 / 4 ≤ w.weights (p 0)) :
    ∃ r t, capWeights p r t = w := by
  let a := w.weights (p 0); let b := w.weights (p 1); let c := w.weights (p 2)
  have sum : a + b + c = 1 := by
    have s := Equiv.sum_comp p (fun j ↦ w.weights j)
    rw [w.total_of_fintype, Fin.sum_univ_three] at s
    exact s
  have hb : 0 ≤ b := w.nonneg _; have hc : 0 ≤ c := w.nonneg _; change 1 / 4 ≤ a at h
  let r : I := ⟨(b + c) * 4 / 3, by constructor <;> linarith⟩
  let t : I := if b + c = 0 then 0 else
    ⟨c / (b + c), unitInterval.div_mem hc (by linarith) (by linarith)⟩
  have et : (b + c) * t.val = c := by
    by_cases hz : b + c = 0
    · rw [hz, zero_mul]; linarith
    · simp [t, hz]; field_simp
  refine ⟨r, t, ?_⟩; apply StdSimplex.ext; apply Finsupp.ext; intro j
  obtain ⟨i, rfl⟩ := p.surjective j; rw [cap_apply]; fin_cases i
  · change 1 - 3 / 4 * ((b + c) * 4 / 3) = a; linarith
  · change 3 / 4 * ((b + c) * 4 / 3) * (1 - t.val) = b; nlinarith
  · change 3 / 4 * ((b + c) * 4 / 3) * t.val = c; nlinarith

namespace Chambers
variable {D : Type*} (C : Chambers D) (p : Equiv.Perm (Fin 3))
def ends : Ends D where
  left := C.across (p 2)
  right := C.across (p 1)
  left_sq := C.back _
  right_sq := C.back _
  left_free := C.other _
  right_free := C.other _

variable {a : D} (q : (C.ends p).Tour a)

@[expose]
def row (i : Fin q.length) (b : Bool) : D := if b then q.odd i else q.even i

lemma row_eq (i j : Fin q.length) (b c : Bool) :
    C.row p q i b = C.row p q j c ↔ i = j ∧ b = c := by
  cases b <;> cases c <;>
    simp [row, q.even_inj.eq_iff, q.odd_inj.eq_iff, q.apart, Ne.symm (q.apart j i)]

lemma row_right (i : Fin q.length) (b : Bool) :
    C.across (p 1) (C.row p q i b) = C.row p q i (!b) := by
  cases b
  · exact q.cross i
  · exact (congrArg (C.across (p 1)) (q.cross i).symm).trans (C.back _ _)

lemma row_left (i : Fin q.length) :
    C.across (p 2) (q.odd i) = q.even (finRotate q.length i) :=
  (q.next i).trans (congrArg q.even (Angle.rotate_eq i).symm)

/-- **The alternating sector tour covers the entire component at a marked vertex.**

Fix a vertex color and a starting chamber. A chamber can be reached without crossing
the side opposite that color exactly when its label occurs in one of the two rows of the
marked alternating tour.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
lemma in_rows (d : D) : C.Walk (fun i ↦ i ≠ p 0) a d ↔ ∃ i b, C.row p q i b = d := by
  have reach (i : Fin q.length) : C.Walk (fun j ↦ j ≠ p 0) a (q.even i) := by
    obtain ⟨i, hi⟩ := i; induction i with
    | zero => rw [q.starts]; exact .refl _
    | succ i ih =>
      let j : Fin q.length := ⟨i, by omega⟩
      have one : C.Walk (fun j ↦ j ≠ p 0) (q.even j) (q.odd j) :=
        .rel _ _ ⟨p 1, p.injective.ne (by decide), q.cross j⟩
      have eq : finRotate q.length j = ⟨i + 1, hi⟩ :=
        (Angle.rotate_eq j).trans (Fin.ext (Nat.mod_eq_of_lt hi))
      exact .trans _ _ _ (ih j.isLt) (.trans _ _ _ one (.rel _ _
        ⟨p 2, p.injective.ne (by decide), (C.row_left p q j).trans (congrArg q.even eq)⟩))
  let active (d : D) := ∃ i b, C.row p q i b = d
  have stable (i : Fin 3) (ne : i ≠ p 0) (d : D) (h : active d) : active (C.across i d) := by
    obtain ⟨k, b, rfl⟩ := h; obtain ⟨j, rfl⟩ := p.surjective i; fin_cases j
    · exact (ne rfl).elim
    · exact ⟨k,!b, (C.row_right p q k b).symm⟩
    · cases b
      · obtain ⟨j, eq⟩ := (finRotate q.length).surjective k; subst k
        exact ⟨j, true,
          ((congrArg (C.across (p 2)) (C.row_left p q j).symm).trans (C.back _ _)).symm⟩
      · exact ⟨finRotate q.length k, false, (C.row_left p q k).symm⟩
  have equiv (x y : D) (h : C.Walk (fun i ↦ i ≠ p 0) x y) : active x ↔ active y := by
    induction h with
    | rel x y h =>
      obtain ⟨i, ne, rfl⟩ := h
      exact ⟨stable i ne x, fun h ↦ C.back i x ▸ stable i ne _ h⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  constructor
  · intro h; exact (equiv a d h).mp ⟨_, false, q.starts⟩
  · rintro ⟨i, b, rfl⟩; cases b
    · exact reach i
    · exact .trans _ _ _ (reach i) (.rel _ _ ⟨p 1, p.injective.ne (by decide), q.cross i⟩)

end Chambers
end TriangleSurface
