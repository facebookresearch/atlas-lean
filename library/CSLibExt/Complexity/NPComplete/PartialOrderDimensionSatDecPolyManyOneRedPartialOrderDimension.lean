/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.Sort

/-!
# SAT reduces to PARTIAL ORDER DIMENSION

`satDec_polyManyOneRed_partialOrderDimension` composes the SAT reduction to graph
3-colorability with a reduction to partial order dimension. A graph on `n` vertices gives a
two-level order whose dimension is at most `n + 5` exactly when the graph is 3-colorable.
A coloring supplies three linear extensions for the color classes, one per vertex for the
off-diagonal nonedges, and two to separate vertices within each level. Conversely, reserving
one extension per vertex and two for the guard pairs leaves at most three for a coloring.
The reduction writes the order's adjacency matrix row by row in polynomial time.

M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN7] PARTIAL ORDER
DIMENSION.
M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on
Algebraic and Discrete Methods 3(3) (1982), 351-358.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

open BitstringEncoding ComplexityTheory Cslib.Complexity Cslib.Complexity.Karp

private inductive Point (ι : Type)
  | orig (i : ι)
  | first (i : ι)
  | second (i : ι)
  | guard (i : Fin 2)
  deriving DecidableEq

private abbrev Vertex (ι : Type) := Point ι ⊕ Point ι

private def pointParts (n : ℕ) : Point (Fin n) ≃ Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin 2)) where
  toFun
    | .orig i => .inl i
    | .first i => .inr (.inl i)
    | .second i => .inr (.inr (.inl i))
    | .guard i => .inr (.inr (.inr i))
  invFun
    | .inl i => .orig i
    | .inr (.inl i) => .first i
    | .inr (.inr (.inl i)) => .second i
    | .inr (.inr (.inr i)) => .guard i
  left_inv := by intro a; cases a <;> rfl
  right_inv := by rintro (a | a | a | a) <;> rfl

private instance instPointFintype (n : ℕ) : Fintype (Point (Fin n)) :=
  Fintype.ofEquiv _ (pointParts n).symm

private abbrev width (n : ℕ) := n + (n + (n + 2))
private abbrev size (n : ℕ) := width n + width n

private def pointIndex (n : ℕ) : Point (Fin n) ≃ Fin (width n) :=
  (pointParts n).trans <|
    (Equiv.sumCongr (Equiv.refl _) <|
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans finSumFinEquiv

private def vertexIndex (n : ℕ) : Vertex (Fin n) ≃ Fin (size n) :=
  (Equiv.sumCongr (pointIndex n) (pointIndex n)).trans finSumFinEquiv

private def off {ι : Type} [BEq ι] (A : ι → ι → Bool) (i j : ι) : Bool :=
  (i != j) && !(A i j)

private def link {ι : Type} [BEq ι] (A : ι → ι → Bool) : Point ι → Point ι → Bool
  | .orig i, .orig j => A i j
  | .second i, .orig j => !off A i j
  | .orig i, .first j | .first i, .first j | .second i, .first j
  | .second i, .second j => i != j
  | .guard i, .guard j => i != j
  | _, _ => true

private def edge {ι : Type} [BEq ι] (A : ι → ι → Bool) : Vertex ι → Vertex ι → Bool
  | .inl a, .inr b => link A a b
  | _, _ => false

private def target {n : ℕ} (A : Fin n → Fin n → Bool) : PartialOrderDimensionInstance :=
  (List.ofFn fun i : Fin (size n) =>
    List.ofFn fun j : Fin (size n) => edge A ((vertexIndex n).symm i) ((vertexIndex n).symm j),
    n + 5)

private def index {n : ℕ} (A : Fin n → Fin n → Bool) :
    Vertex (Fin n) ≃ Fin (target A).1.length :=
  (vertexIndex n).trans (finCongr (by simp only [target, List.length_ofFn]))

private theorem arc_index {n : ℕ} (A : Fin n → Fin n → Bool) (u v : Vertex (Fin n)) :
    Arc (target A) (index A u) (index A v) ↔ edge A u v := by
  let grid := List.ofFn fun i : Fin (size n) =>
    List.ofFn fun j : Fin (size n) => edge A ((vertexIndex n).symm i) ((vertexIndex n).symm j)
  change (grid.getD (vertexIndex n u).val []).getD (vertexIndex n v).val false = true ↔ _
  have get {α : Type} (f : Fin (size n) → α) (i : Fin (size n)) (d : α) :
      (List.ofFn f).getD i.val d = f i := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),
      List.getElem_ofFn]
  unfold grid
  rw [get, get, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem wellFormed_target {n : ℕ} (A : Fin n → Fin n → Bool) :
    WellFormed (target A) := by
  have trans : ∀ u v w : Vertex (Fin n), edge A u v → edge A v w → edge A u w := by
    rintro (u | u) (v | v) (w | w) <;> simp [edge]
  have irrefl : ∀ u : Vertex (Fin n), ¬ edge A u u := by rintro (u | u) <;> simp [edge]
  have htrans : ∀ u v w, Arc (target A) u v → Arc (target A) v w → Arc (target A) u w := by
    intro u v w
    obtain ⟨a, rfl⟩ := (index A).surjective u
    obtain ⟨b, rfl⟩ := (index A).surjective v
    obtain ⟨c, rfl⟩ := (index A).surjective w
    simpa only [arc_index] using trans a b c
  have path {a b} (h : Relation.TransGen (Arc (target A)) a b) : Arc (target A) a b := by
    induction h with
    | single h => exact h
    | tail _ h ih => exact htrans _ _ _ ih h
  refine ⟨?_, ?_, htrans, by change 0 < n + 5; omega, ?_⟩
  · intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp only [target, List.length_ofFn]
  · intro u h
    obtain ⟨a, rfl⟩ := (index A).surjective u
    exact irrefl a ((arc_index A a a).mp (path h))
  · change n + 5 ≤ (List.ofFn _).length ^ 2
    simp only [List.length_ofFn]
    rw [pow_two]
    have hn : n + 5 ≤ size n * 2 := by dsimp [size, width]; omega
    have hs : 2 ≤ size n := by dsimp [size, width]; omega
    exact hn.trans (Nat.mul_le_mul_left _ hs)

private def rowStage {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n) : Vertex (Fin n) → ℕ
  | .inl (.orig j) => if i = j then 4 else 0
  | .inl (.first j) => if i = j then 2 else 0
  | .inl (.second j) => if i = j then 6 else 0
  | .inl (.guard _) => 0
  | .inr (.orig j) => if off A i j then 3 else 7
  | .inr (.first j) => if i = j then 1 else 7
  | .inr (.second j) => if i = j then 5 else 7
  | .inr (.guard _) => 7

private def colorStage {n : ℕ} (c : Fin n → Fin 3) (k : Fin 3) : Vertex (Fin n) → ℕ
  | .inl (.orig i) => if c i = k then 2 else 0
  | .inl _ => 0
  | .inr (.orig i) => if c i = k then 1 else 3
  | .inr _ => 3

private def guardStage {n : ℕ} (i : Fin 2) : Vertex (Fin n) → ℕ
  | .inl (.guard j) => if i = j then 3 else 0
  | .inl _ => 1
  | .inr (.guard j) => if i = j then 2 else 5
  | .inr _ => 4

private theorem rowStage_extends {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin n)
    {a b : Vertex (Fin n)} (h : edge A a b) : rowStage A r a < rowStage A r b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [edge, Bool.false_eq_true] at h
  cases a <;> cases b <;>
    simp only [link, rowStage, bne_iff_ne] at h ⊢ <;>
    (try split_ifs at *) <;> simp_all [off]

private theorem colorStage_extends {n : ℕ} {A : Fin n → Fin n → Bool}
    {c : Fin n → Fin 3} (hc : ∀ i j, A i j → c i ≠ c j) (k : Fin 3)
    {a b : Vertex (Fin n)} (h : edge A a b) : colorStage c k a < colorStage c k b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [edge, Bool.false_eq_true] at h
  cases a <;> cases b <;> simp only [colorStage] <;> (try split_ifs) <;> try omega
  rename_i hi hj
  exact (hc _ _ h (hi.trans hj.symm)).elim

private theorem guardStage_extends {n : ℕ} {A : Fin n → Fin n → Bool} (i : Fin 2)
    {a b : Vertex (Fin n)} (h : edge A a b) : guardStage i a < guardStage i b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [edge, Bool.false_eq_true] at h
  cases a <;> cases b <;> simp only [guardStage] <;> (try split_ifs) <;> try omega
  simp_all [link]

private theorem cross_nonedge_reversed {n : ℕ} {A : Fin n → Fin n → Bool}
    (c : Fin n → Fin 3) (a b : Point (Fin n)) (h : ¬ link A a b) :
    (∃ i, rowStage A i (.inr b) < rowStage A i (.inl a)) ∨
    (∃ i, colorStage c i (.inr b) < colorStage c i (.inl a)) ∨
    ∃ i, guardStage i (.inr b) < guardStage i (.inl a) := by
  cases a <;> cases b <;> simp only [link, Bool.not_eq_true, not_true_eq_false] at h
  case orig.orig i j =>
    by_cases hij : i = j
    · subst j
      exact Or.inr (Or.inl ⟨c i, by simp [colorStage]⟩)
    · exact Or.inl ⟨i, by simp [rowStage, off, hij, h]⟩
  case orig.first i j =>
    have : i = j := by simpa using h
    subst j
    exact Or.inl ⟨i, by simp [rowStage]⟩
  case first.first i j =>
    have : i = j := by simpa using h
    subst j
    exact Or.inl ⟨i, by simp [rowStage]⟩
  case second.orig i j =>
    have : off A i j = true := by simpa using h
    exact Or.inl ⟨i, by simp [rowStage, this]⟩
  case second.first i j =>
    have : i = j := by simpa using h
    subst j
    exact Or.inl ⟨i, by simp [rowStage]⟩
  case second.second i j =>
    have : i = j := by simpa using h
    subst j
    exact Or.inl ⟨i, by simp [rowStage]⟩
  case guard.guard i j =>
    have : i = j := by simpa using h
    subst j
    exact Or.inr (Or.inr ⟨i, by simp [guardStage]⟩)

private def key {n : ℕ} (s : Vertex (Fin n) → ℕ) (rev : Bool) (a : Vertex (Fin n)) :
    ℕ ×ₗ Fin (size n) :=
  toLex (s a, if rev then (vertexIndex n a).rev else vertexIndex n a)

private theorem key_injective {n : ℕ} (s : Vertex (Fin n) → ℕ) (rev : Bool) :
    Function.Injective (key s rev) := by
  intro a b h
  have e := congrArg (fun t : ℕ ×ₗ Fin (size n) => (ofLex t).2) h
  apply (vertexIndex n).injective
  cases rev <;> simpa [key] using e

private noncomputable def rank {n : ℕ} (A : Fin n → Fin n → Bool)
    (s : Vertex (Fin n) → ℕ) (rev : Bool) : Vertex (Fin n) ≃ Fin (target A).1.length :=
  letI _instVertexOrder : LinearOrder (Vertex (Fin n)) :=
    LinearOrder.lift' (key s rev) (key_injective s rev)
  (Fintype.orderIsoFinOfCardEq (Vertex (Fin n))
    ((Fintype.card_congr (index A)).trans (Fintype.card_fin _))).symm.toEquiv

private theorem rank_lt {n : ℕ} (A : Fin n → Fin n → Bool)
    (s : Vertex (Fin n) → ℕ) (rev : Bool) (a b : Vertex (Fin n)) :
    rank A s rev a < rank A s rev b ↔ key s rev a < key s rev b := by
  let instVertexOrder : LinearOrder (Vertex (Fin n)) :=
    LinearOrder.lift' (key s rev) (key_injective s rev)
  exact (Fintype.orderIsoFinOfCardEq (Vertex (Fin n))
    ((Fintype.card_congr (index A)).trans (Fintype.card_fin _))).symm.lt_iff_lt

private theorem key_lt_of_stage_lt {n : ℕ} {s : Vertex (Fin n) → ℕ} {a b : Vertex (Fin n)}
    (rev : Bool) (h : s a < s b) : key s rev a < key s rev b :=
  Prod.Lex.left _ _ h

private theorem guards_separate {n : ℕ} (a b : Vertex (Fin n)) (hne : a ≠ b)
    (h : ∀ x y, a = Sum.inl x → b = Sum.inr y → False) :
    ∃ i : Fin 2, key (guardStage i) (i == 1) b < key (guardStage i) (i == 1) a := by
  have normal {x y : Vertex (Fin n)} (hd : x ≠ y) (hx : ∀ i, guardStage i x = guardStage i y) :
      ∃ i : Fin 2, key (guardStage i) (i == 1) y < key (guardStage i) (i == 1) x := by
    have hn : vertexIndex n x ≠ vertexIndex n y := fun e => hd ((vertexIndex n).injective e)
    rcases lt_or_gt_of_ne hn with e | e
    · refine ⟨1, ?_⟩
      simp only [key, beq_self_eq_true, ↓reduceIte, hx 1]
      exact Prod.Lex.right _ (by simpa using e)
    · refine ⟨0, ?_⟩
      change toLex (guardStage 0 y, vertexIndex n y) <
        toLex (guardStage 0 x, vertexIndex n x)
      rw [hx 0]
      exact Prod.Lex.right _ e
  have other (j : Fin 2) : ∃ i : Fin 2, i ≠ j :=
    ⟨j.rev, by fin_cases j <;> decide⟩
  rcases a with a | a <;> rcases b with b | b
  · cases a <;> cases b <;> try exact normal hne (fun _ => rfl)
    case guard.guard i j =>
      have hij : i ≠ j := fun e => hne (by rw [e])
      exact ⟨i, key_lt_of_stage_lt _ (by simp [guardStage, hij])⟩
    all_goals
      rename_i i j
      first
      | exact ⟨i, key_lt_of_stage_lt _ (by simp [guardStage])⟩
      | obtain ⟨l, hl⟩ := other j
        exact ⟨l, key_lt_of_stage_lt _ (by simp [guardStage, hl])⟩
  · exact (h a b rfl rfl).elim
  · have above (i : Fin 2) : 2 ≤ guardStage i (.inr a) := by
      cases a <;> simp only [guardStage] <;> (try split_ifs) <;> omega
    cases b
    case guard j =>
      obtain ⟨i, hi⟩ := other j
      refine ⟨i, key_lt_of_stage_lt _ (lt_of_lt_of_le ?_ (above i))⟩
      simp [guardStage, hi]
    all_goals
      exact ⟨0, key_lt_of_stage_lt _ (lt_of_lt_of_le Nat.one_lt_two (above 0))⟩
  · cases a <;> cases b <;> try exact normal hne (fun _ => rfl)
    case guard.guard i j =>
      have hij : i ≠ j := fun e => hne (by rw [e])
      exact ⟨j, key_lt_of_stage_lt _ (by simp [guardStage, hij.symm])⟩
    all_goals
      rename_i i j
      first
      | exact ⟨j, key_lt_of_stage_lt _ (by simp [guardStage])⟩
      | obtain ⟨l, hl⟩ := other i
        exact ⟨l, key_lt_of_stage_lt _ (by simp [guardStage, hl])⟩

set_option maxHeartbeats 800000 in
-- Elaborating the family of permutations across both finite equivalences takes extra heartbeats.
private theorem feasible_of_color {n : ℕ} {A : Fin n → Fin n → Bool} {c : Fin n → Fin 3}
    (hc : ∀ i j, A i j → c i ≠ c j) : PartialOrderDimensionFeasible (target A) := by
  let slot : (Fin n ⊕ (Fin 3 ⊕ Fin 2)) ≃ Fin (n + 5) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let r : (Fin n ⊕ (Fin 3 ⊕ Fin 2)) → (Vertex (Fin n) ≃ Fin (target A).1.length)
    | .inl i => rank A (rowStage A i) false
    | .inr (.inl i) => rank A (colorStage c i) false
    | .inr (.inr i) => rank A (guardStage i) (i == 1)
  refine ⟨n + 5, le_rfl, fun j => (index A).symm.trans (r (slot.symm j)), ?_⟩
  intro u v
  obtain ⟨a, rfl⟩ := (index A).surjective u
  obtain ⟨b, rfl⟩ := (index A).surjective v
  simp only [arc_index, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [← slot.forall_congr_right]
  simp only [Equiv.symm_apply_apply]
  constructor
  · intro h j
    rcases j with (i | i | i)
    · exact (rank_lt ..).mpr (key_lt_of_stage_lt _ (rowStage_extends A i h))
    · exact (rank_lt ..).mpr (key_lt_of_stage_lt _ (colorStage_extends hc i h))
    · exact (rank_lt ..).mpr (key_lt_of_stage_lt _ (guardStage_extends i h))
  · intro h
    by_contra hn
    have hne : a ≠ b := fun e => (lt_irrefl _ (e ▸ h (.inr (.inr 0))))
    by_cases hab : ∃ x y, a = Sum.inl x ∧ b = Sum.inr y
    · obtain ⟨x, y, rfl, rfl⟩ := hab
      rcases cross_nonedge_reversed c x y hn with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (not_lt_of_gt (h (.inl i))) ((rank_lt A _ _ _ _).mpr (key_lt_of_stage_lt _ hi))
      · exact (not_lt_of_gt (h (.inr (.inl i)))) ((rank_lt A _ _ _ _).mpr (key_lt_of_stage_lt _ hi))
      · exact (not_lt_of_gt (h (.inr (.inr i)))) ((rank_lt A _ _ _ _).mpr (key_lt_of_stage_lt _ hi))
    · obtain ⟨i, hi⟩ := guards_separate a b hne (fun x y hx hy => hab ⟨x, y, hx, hy⟩)
      exact (not_lt_of_gt (h (.inr (.inr i)))) ((rank_lt A _ _ _ _).mpr hi)

private theorem color_of_feasible {n : ℕ} {A : Fin n → Fin n → Bool}
    (hsym : ∀ i j, A i j = A j i) (hirr : ∀ i, A i i = false)
    (h : PartialOrderDimensionFeasible (target A)) :
    ∃ c : Fin n → Fin 3, ∀ i j, A i j → c i ≠ c j := by
  classical
  obtain ⟨k, hk, σ, hσ⟩ := h
  let precedes (j : Fin k) (u v : Vertex (Fin n)) := σ j (index A u) < σ j (index A v)
  let rev (j : Fin k) (u : Point (Fin n)) := precedes j (.inr u) (.inl u)
  have realize (u v : Vertex (Fin n)) : edge A u v ↔ ∀ j, precedes j u v :=
    (arc_index A u v).symm.trans (hσ _ _)
  have reversePair (u : Point (Fin n)) (hu : ¬ link A u u) : ∃ j, rev j u := by
    have hne : ∀ j, σ j (index A (.inl u)) ≠ σ j (index A (.inr u)) :=
      fun j e => Sum.inl_ne_inr ((index A).injective ((σ j).injective e))
    have hn : ¬ ∀ j, precedes j (.inl u) (.inr u) :=
      fun h => hu ((realize _ _).mpr h)
    obtain ⟨j, hj⟩ := not_forall.mp hn
    exact ⟨j, (lt_or_gt_of_ne (hne j)).resolve_left hj⟩
  have conflict {j l : Fin k} {u v : Point (Fin n)} (hu : rev j u) (hv : rev l v)
      (h₁ : link A u v) (h₂ : link A v u) : j ≠ l := by
    intro e
    subst l
    have h₁' := (realize (.inl u) (.inr v)).mp h₁ j
    have h₂' := (realize (.inl v) (.inr u)).mp h₂ j
    exact (lt_irrefl _) (lt_trans hu (lt_trans h₁' (lt_trans hv h₂')))
  choose raw hraw using fun i : Fin n => reversePair (.orig i) (by simp [link, hirr])
  choose pickFirst hfirst using fun i : Fin n => reversePair (.first i) (by simp [link])
  choose pickSecond hsecond using fun i : Fin n => reversePair (.second i) (by simp [link])
  choose pickGuard hguard using fun i : Fin 2 => reversePair (.guard i) (by simp [link])
  have raw_first {i j : Fin n} (hne : i ≠ j) : raw i ≠ pickFirst j :=
    conflict (hraw i) (hfirst j) (by simp [link, hne]) (by simp [link])
  have raw_guard (i : Fin n) (j : Fin 2) : raw i ≠ pickGuard j :=
    conflict (hraw i) (hguard j) (by simp [link]) (by simp [link])
  have second_first {i j : Fin n} (hne : i ≠ j) : pickSecond i ≠ pickFirst j :=
    conflict (hsecond i) (hfirst j) (by simp [link, hne]) (by simp [link])
  have second_guard (i : Fin n) (j : Fin 2) : pickSecond i ≠ pickGuard j :=
    conflict (hsecond i) (hguard j) (by simp [link]) (by simp [link])
  have raw_second {i j : Fin n} (e : raw i = pickSecond j) : off A j i := by
    by_contra hn
    exact conflict (hraw i) (hsecond j) (by simp [link]) (by simpa [link] using hn) e
  have second_second {i j : Fin n} (hne : i ≠ j) : pickSecond i ≠ pickSecond j :=
    conflict (hsecond i) (hsecond j) (by simp [link, hne]) (by simp [link, hne.symm])
  let reserve : (Fin n ⊕ Fin 2) → Fin k := Sum.elim pickFirst pickGuard
  have hinj : Function.Injective reserve := by
    rintro (i | i) (j | j) eq
    · congr 1
      by_contra hne
      have hne' : i ≠ j := hne
      exact conflict (hfirst i) (hfirst j) (by simp [link, hne']) (by simp [link, hne'.symm]) eq
    · exact (conflict (hfirst i) (hguard j) (by simp [link]) (by simp [link]) eq).elim
    · exact (conflict (hfirst j) (hguard i) (by simp [link]) (by simp [link]) eq.symm).elim
    · congr 1
      by_contra hne
      have hne' : i ≠ j := hne
      exact conflict (hguard i) (hguard j) (by simp [link, hne']) (by simp [link, hne'.symm]) eq
  let reserved : Finset (Fin k) := Finset.univ.image reserve
  have hreserved : reserved.card = n + 2 := by
    simp [reserved, Finset.card_image_of_injective _ hinj]
  let free := reservedᶜ
  have hfree : free.card ≤ 3 := by
    have hcard := Finset.card_compl reserved
    simp only [Fintype.card_fin, hreserved] at hcard
    change k ≤ n + 5 at hk
    dsimp only [free]
    omega
  let adjust (i : Fin n) := if raw i = pickFirst i then pickSecond i else raw i
  have hadjust (i : Fin n) : adjust i ∈ free := by
    simp only [free, reserved, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨j | j, he⟩
    · by_cases hji : i = j
      · subst j
        by_cases eq : raw i = pickFirst i
        · have hdiag : ¬ off A i i := by simp [off]
          exact hdiag (raw_second (eq.trans (by simpa [reserve, adjust, eq] using he)))
        · exact eq (by simpa [reserve, adjust, eq] using he.symm)
      · by_cases eq : raw i = pickFirst i
        · exact second_first hji (by simpa [reserve, adjust, eq] using he.symm)
        · exact raw_first hji (by simpa [reserve, adjust, eq] using he.symm)
    · by_cases eq : raw i = pickFirst i
      · exact second_guard i j (by simpa [reserve, adjust, eq] using he.symm)
      · exact raw_guard i j (by simpa [reserve, adjust, eq] using he.symm)
  have proper (i j : Fin n) (hij : A i j) : adjust i ≠ adjust j := by
    have hji : A j i := by rwa [← hsym i j]
    have hne : i ≠ j := by
      rintro rfl
      simp [hirr] at hij
    have ni : ¬ off A i j := by simp [off, hij]
    have nj : ¬ off A j i := by simp [off, hji]
    intro e
    by_cases hi : raw i = pickFirst i <;> by_cases hj : raw j = pickFirst j <;>
      simp only [adjust, hi, hj, ↓reduceIte] at e
    · exact second_second hne e
    · exact ni (raw_second e.symm)
    · exact nj (raw_second e)
    · exact conflict (hraw i) (hraw j) hij hji e
  let emb : free ↪ Fin 3 :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe free)).toEmbedding.trans
      ⟨Fin.castLE hfree, Fin.castLE_injective hfree⟩
  exact ⟨fun i => emb ⟨adjust i, hadjust i⟩,
    fun i j h e => proper i j h (congrArg Subtype.val (emb.injective e))⟩

open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyLengthLe polySize)

private abbrev Word := List Bool

-- The counter and its padding can shrink while the output grows. The fixed pad
-- parameter is a bound for one output chunk, independent of the current counter.
private def tape (x w : Word) (credit : ℕ) (out : Word) : Word :=
  delimit x ++ delimit (List.replicate credit false) ++
    (delimit (List.replicate ((w.length + credit) ^ 2) false) ++ delimit w ++ out)

private def emitStep (f : Word → ℕ → Word) (s : Word) : Word :=
  let suffix := afterFrame (afterFrame (afterFrame s))
  let count := firstFrame suffix
  let x := firstFrame s
  let credit := (firstFrame (afterFrame s)).length
  let next := tape x count.tail credit (f x count.tail.length ++ afterFrame suffix)
  if count.isEmpty || decide (s.length < next.length) then s else next

private theorem polyTape {x w credit out : Word → Word}
    (hx : IsPolyTime x) (hw : IsPolyTime w) (hc : IsPolyTime credit) (ho : IsPolyTime out) :
    IsPolyTime fun s => tape (x s) (w s) (credit s).length (out s) := by
  have norm {g : Word → Word} (hg : IsPolyTime g) :
      IsPolyTime fun s => List.replicate (g s).length false := by
    simpa only [Function.comp_def, Polynomial.eval_X] using hg.comp (polySize Polynomial.X)
  have hprod : IsPolyTime fun s =>
      List.replicate (((w s).length + (credit s).length) ^ 2) false := by
    have eval (m : ℕ) : (Polynomial.X * Polynomial.X : Polynomial ℕ).eval m = m ^ 2 := by
      rw [pow_two, Polynomial.eval_mul, Polynomial.eval_X]
    convert (polyAppend hw hc).comp (polySize (Polynomial.X * Polynomial.X)) using 2 with s
    change List.replicate (((w s).length + (credit s).length) ^ 2) false =
      List.replicate ((Polynomial.X * Polynomial.X : Polynomial ℕ).eval (w s ++ credit s).length)
        false
    rw [List.length_append, eval]
  simpa only [tape, List.append_assoc] using
    polyPack hx (polyPack (norm hc) (polyPack hprod (polyPack hw ho)))

private theorem emitStep_run {f : Word → ℕ → Word} (x w : Word) (credit : ℕ)
    (hb : ∀ i < w.length, (f x i).length ≤ credit) (out : Word) (j : ℕ)
    (hj : w.length ≤ j) :
    (emitStep f)^[j] (tape x w credit out) =
      tape x [] credit ((List.range w.length).flatMap (f x) ++ out) := by
  induction w generalizing j out with
  | nil =>
    simp only [List.length_nil, List.range_zero, List.flatMap_nil, List.nil_append]
    exact Function.iterate_fixed (by simp [emitStep, tape, List.append_assoc]) j
  | cons b w ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      have hp := hb w.length (by simp)
      have hl : (tape x w credit (f x w.length ++ out)).length ≤
          (tape x (b :: w) credit out).length := by
        simp only [tape, List.length_append, List.length_cons, length_delimit,
          List.length_replicate]
        have expand : (w.length + 1 + credit) ^ 2 =
            (w.length + credit) ^ 2 + 2 * (w.length + credit) + 1 := by ring
        rw [expand]
        omega
      have hs : emitStep f (tape x (b :: w) credit out) =
          tape x w credit (f x w.length ++ out) := by
        have hparse (x w : Word) (c : ℕ) (o : Word) : firstFrame (tape x w c o) = x := by
          simp only [tape, List.append_assoc, firstFrame_delimit]
        have hr (x w : Word) (c : ℕ) (o : Word) :
            afterFrame (afterFrame (afterFrame (tape x w c o))) = delimit w ++ o := by
          simp only [tape, List.append_assoc, afterFrame_delimit]
        have hc (x w : Word) (c : ℕ) (o : Word) :
            (firstFrame (afterFrame (tape x w c o))).length = c := by
          simp only [tape, List.append_assoc, afterFrame_delimit, firstFrame_delimit,
            List.length_replicate]
        simp only [emitStep, hparse, hr, hc, firstFrame_delimit, afterFrame_delimit,
          List.tail_cons, List.isEmpty_cons, not_lt.mpr hl, decide_false, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
      have hb' (i : ℕ) (hi : i < w.length) : (f x i).length ≤ credit :=
        hb i (by simp only [List.length_cons]; omega)
      rw [Function.iterate_succ_apply, hs, ih hb' _ _ (by simpa using hj)]
      simp [List.range_succ]

private theorem polyEmit {w : Word → Word} {f : Word → ℕ → Word} (hw : IsPolyTime w)
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime fun x => (List.range (w x).length).flatMap (f x) := by
  have hid : IsPolyTime (id : Word → Word) := polyDecode polyEncode
  have hrest := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have hcount := hrest.comp polyFirstFrame
  have htail := hcount.comp polyTail
  have hcredit := polyAfterFrame.comp polyFirstFrame
  have hout := hrest.comp polyAfterFrame
  have hchunk : IsPolyTime fun s =>
      f (firstFrame s) (firstFrame (afterFrame (afterFrame (afterFrame s)))).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame htail).comp hf
  have hnext := polyTape polyFirstFrame htail hcredit (polyAppend hchunk hout)
  have hstep : IsPolyTime (emitStep f) := by
    apply polyIte _ hid hnext
    refine IsPolyTime.combine Bool.or (hcount.comp polyIsEmpty) ?_
    convert polyNotB ((polyPair hid hnext).comp polyLengthLe) using 2 with s
    rw [Bool.eq_iff_iff]
    simp
  have iter := hstep.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, emitStep]
    split_ifs with h
    · exact le_rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
      omega)
  obtain ⟨q, hq⟩ := hf.length_bound
  have initial := polyTape hid hw ((polyPack hid hw).comp (polySize q)) (polyConst [])
  have result := (initial.comp iter).comp hout
  convert result using 2 with x
  simp only [Function.comp_apply, List.length_replicate]
  let credit := q.eval (delimit x ++ w x).length
  change _ = afterFrame (afterFrame (afterFrame (afterFrame
    ((emitStep f)^[(bitEncode (tape x (w x) credit [])).length + 1]
      (tape x (w x) credit [])))))
  have hb (i : ℕ) (hi : i < (w x).length) : (f x i).length ≤ credit := by
    have hh := hq (delimit x ++ List.replicate i false)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at hh
    apply hh.trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, List.length_replicate]
    omega
  rw [emitStep_run x (w x) credit hb [] _ (by simp [tape, length_bitEncode_bits]; omega)]
  simp [tape, List.append_assoc]

-- The initial run gives the graph's vertex count. Each pair of unary endpoints
-- becomes a frame whose payload has two delimited unary fields.
private def countBits : Word → Word :=
  scan (fun s b : Bool => (s && b, if s && b then [true] else [])) (fun _ => []) true

private theorem countBits_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    countBits (encodeE n es) = List.replicate n true := by
  let read := scan (fun s b : Bool => (s && b, if s && b then [true] else [])) (fun _ => [])
  have stop (x : Word) : read false x = [] := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [read, scan] using ih
  have run (m : ℕ) (x : Word) : read true (List.replicate m true ++ false :: x) =
      List.replicate m true := by
    induction m with
    | zero => simpa [read, scan] using stop x
    | succ m ih => simpa [read, List.replicate_succ, scan] using congrArg (true :: ·) ih
  exact run n _

private def readEdgesStep : Option Bool → Bool → Option Bool × Word
  | none, b => (if b then none else some false, [])
  | some false, true => (some false, [true, true, true, true])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, true])
  | some true, false => (some false, [false])

private def readEdges : Word → Word := scan readEdgesStep (fun _ => []) none

private def pairWord (i j : ℕ) : Word := delimit (List.replicate i true) ++ List.replicate j true

private theorem readEdges_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readEdges (encodeE n es) = es.flatMap fun (i, j) => delimit (pairWord i j) := by
  let read := scan readEdgesStep (fun _ => [])
  have start (m : ℕ) (s : Word) :
      read none (List.replicate m true ++ false :: s) = read (some false) s := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [read, List.replicate_succ, scan, readEdgesStep] using ih
  have last (j : ℕ) (s : Word) :
      read (some true) (List.replicate j true ++ false :: s) =
        delimit (List.replicate j true) ++ read (some false) s := by
    induction j with
    | zero => rfl
    | succ j ih => simp [read, List.replicate_succ, scan, readEdgesStep, delimit, ← ih]
  have first (i j : ℕ) (s : Word) : read (some false)
      (List.replicate i true ++ false :: (List.replicate j true ++ false :: s)) =
      delimit (pairWord i j) ++ read (some false) s := by
    induction i with
    | zero => simpa [read, scan, readEdgesStep, pairWord, delimit] using
        congrArg (fun w => true :: false :: w) (last j s)
    | succ i ih =>
      simpa [read, List.replicate_succ, scan, readEdgesStep, delimit, pairWord] using
        congrArg (fun w => true :: true :: true :: true :: w) ih
  change read none (encodeE n es) = _
  rw [encodeE, start]
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i, j⟩ := e
    simpa only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, first]
      using congrArg (delimit (pairWord i j) ++ ·) ih

private def samePair (c p : Word) : Bool :=
  decide ((firstFrame c).length = (firstFrame p).length ∧
    (afterFrame c).length = (afterFrame p).length)

private def hit (x : Word) (i j : ℕ) : Bool :=
  anyF samePair (pairWord i j) (readEdges x)

private def adjacent (x : Word) (i j : ℕ) : Bool :=
  (i != j) && (hit x i j || hit x j i)

private theorem hit_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) :
    hit (encodeE n es) i j ↔ (i, j) ∈ es := by
  have hh : es.flatMap (fun (a, b) => delimit (pairWord a b)) =
      ((es.map fun (a, b) => pairWord a b).map delimit).flatten := by
    simp [List.flatMap_def, Function.comp_def]
  rw [hit, readEdges_encodeE, hh]
  simp only [anyF, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map,
    samePair, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, h₁, h₂⟩
    simp only [pairWord, firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h₁ h₂
    simpa [h₁, h₂] using hab
  · intro h
    exact ⟨pairWord i j, ⟨(i, j), h, rfl⟩, rfl, rfl⟩

private theorem polyLenEq {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide ((f s).length = (g s).length) := by
  have direction := (polyPair hf hg).comp polyLengthLe
  have converse := (polyPair hg hf).comp polyLengthLe
  convert IsPolyTime.combine Bool.and direction converse using 2 with s
  change decide ((f s).length = (g s).length) =
    (decide ((g s).length ≤ (f s).length) && decide ((f s).length ≤ (g s).length))
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

private theorem bne_eq_not_decide {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (a b : α) : (a != b) = !decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp

private theorem polyAdjacent {x i j : Word → Word} (hx : IsPolyTime x)
    (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun s => adjacent (x s) (i s).length (j s).length := by
  have rep {f : Word → Word} (hf : IsPolyTime f) :
      IsPolyTime fun s => List.replicate (f s).length true := by
    let step (_ : Unit) (_ : Bool) : Unit × Word := ((), [true])
    have he (w : Word) : scan step (fun _ => []) () w = List.replicate w.length true := by
      induction w with
      | nil => rfl
      | cons b bs ih => simp [step, scan, List.replicate_succ, ih]
    simpa only [Function.comp_def, he] using hf.comp (polyScan step (fun _ => []) ())
  have polyHit {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => hit (x s) (a s).length (b s).length := by
    refine polyAnyF ?_ (polyPack (rep ha) (rep hb)) (hx.comp (polyScan _ _ _))
    convert IsPolyTime.combine Bool.and
      (polyLenEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyLenEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
      using 2 with s
    simp [samePair]
  convert IsPolyTime.combine Bool.and (polyNotB (polyLenEq hi hj))
    (IsPolyTime.combine Bool.or (polyHit hi hj) (polyHit hj hi)) using 2 with s
  simp only [adjacent, bne_eq_not_decide]

private def fromFinPoint {n : ℕ} : Point (Fin n) → Point ℕ
  | .orig i => .orig i.val
  | .first i => .first i.val
  | .second i => .second i.val
  | .guard i => .guard i

private def fromFin {n : ℕ} : Vertex (Fin n) → Vertex ℕ :=
  Sum.map fromFinPoint fromFinPoint

private theorem edge_fromFin {n : ℕ} (A : ℕ → ℕ → Bool) (u v : Vertex (Fin n)) :
    edge A (fromFin u) (fromFin v) = edge (fun i j : Fin n => A i.val j.val) u v := by
  have he (i j : Fin n) : (i.val == j.val) = (i == j) := by
    rw [Bool.eq_iff_iff]
    simp [Fin.ext_iff]
  rcases u with u | u <;> rcases v with v | v <;> try rfl
  cases u <;> cases v <;> simp [fromFin, fromFinPoint, edge, link, off, bne, he]

private def emitPoints (n : ℕ) (f : Point ℕ → Word) : Word :=
  ((List.range n).flatMap fun i => f (.orig i)) ++
    ((List.range n).flatMap fun i => f (.first i)) ++
    ((List.range n).flatMap fun i => f (.second i)) ++ f (.guard 0) ++ f (.guard 1)

private def emitVertices (n : ℕ) (f : Vertex ℕ → Word) : Word :=
  emitPoints n (f ∘ Sum.inl) ++ emitPoints n (f ∘ Sum.inr)

private theorem castLE_eq_castAdd {m n : ℕ} (h : m ≤ m + n) (i : Fin m) :
    i.castLE h = i.castAdd n := rfl

private theorem flatMap_range_ofFn (n : ℕ) (g : ℕ → Word) :
    (List.range n).flatMap g = (List.ofFn fun i : Fin n => g i.val).flatten := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.ofFn_succ']
    simp

private theorem emitPoints_eq (n : ℕ) (g : Point ℕ → Word) :
    emitPoints n g =
      (List.ofFn fun i => g (fromFinPoint ((pointIndex n).symm i))).flatten := by
  simp only [pointIndex, Equiv.symm_trans, Equiv.trans_apply, List.ofFn_add, castLE_eq_castAdd,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply,
    pointParts, Equiv.coe_fn_symm_mk, fromFinPoint, List.flatten_append, emitPoints,
    flatMap_range_ofFn, List.append_assoc]
  simp [List.ofFn_succ]

private theorem emitVertices_eq (n : ℕ) (g : Vertex ℕ → Word) :
    emitVertices n g =
      (List.ofFn fun i => g (fromFin ((vertexIndex n).symm i))).flatten := by
  simp only [vertexIndex, Equiv.symm_trans, Equiv.trans_apply]
  rw [List.ofFn_add]
  simp only [emitVertices, emitPoints_eq, fromFin, Function.comp_def, castLE_eq_castAdd,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    List.flatten_append]

private theorem polyVertices {w : Word → Word} {f : Word → Vertex ℕ → Word}
    (hw : IsPolyTime w)
    (hf : ∀ (tag : ℕ → Point ℕ) (side : Point ℕ → Vertex ℕ),
      (tag = Point.orig ∨ tag = Point.first ∨ tag = Point.second) →
      (side = Sum.inl ∨ side = Sum.inr) →
      IsPolyTime fun s => f (firstFrame s) (side (tag (afterFrame s).length)))
    (hg : ∀ (side : Point ℕ → Vertex ℕ),
      (side = Sum.inl ∨ side = Sum.inr) →
      ∀ k : Fin 2, IsPolyTime fun s => f s (side (.guard k))) :
    IsPolyTime fun s => emitVertices (w s).length (f s) := by
  have both (side : Point ℕ → Vertex ℕ) (hs : side = Sum.inl ∨ side = Sum.inr) :
      IsPolyTime fun s => emitPoints (w s).length (fun p => f s (side p)) :=
    polyAppend (polyAppend (polyAppend (polyAppend
      (polyEmit hw (hf Point.orig side (Or.inl rfl) hs))
      (polyEmit hw (hf Point.first side (Or.inr (Or.inl rfl)) hs)))
      (polyEmit hw (hf Point.second side (Or.inr (Or.inr rfl)) hs)))
      (hg side hs 0)) (hg side hs 1)
  exact polyAppend (both Sum.inl (Or.inl rfl)) (both Sum.inr (Or.inr rfl))

private theorem polyCell {x i j : Word → Word} (hx : IsPolyTime x)
    (hi : IsPolyTime i) (hj : IsPolyTime j)
    (u v : Word → Point ℕ)
    (hu : u = (fun s => .orig (i s).length) ∨ u = (fun s => .first (i s).length) ∨
      u = (fun s => .second (i s).length) ∨ ∃ k, u = fun _ => .guard k)
    (hv : v = (fun s => .orig (j s).length) ∨ v = (fun s => .first (j s).length) ∨
      v = (fun s => .second (j s).length) ∨ ∃ k, v = fun _ => .guard k) :
    IsPolyTime fun s => link (adjacent (x s)) (u s) (v s) := by
  have ne : IsPolyTime fun s => (i s).length != (j s).length := by
    convert polyNotB (polyLenEq hi hj) using 2 with s
    exact bne_eq_not_decide _ _
  have constant (b : Bool) : IsPolyTime (fun _ : Word => b) :=
    polyDecode (polyConst (bitEncode b))
  rcases hu with rfl | rfl | rfl | ⟨a, rfl⟩ <;>
    rcases hv with rfl | rfl | rfl | ⟨b, rfl⟩ <;>
    simp only [link, off] <;> first
    | exact constant _
    | exact ne
    | exact polyAdjacent hx hi hj
    | exact polyNotB (IsPolyTime.combine Bool.and ne (polyNotB (polyAdjacent hx hi hj)))

private theorem polyEdgeRaw {x i j : Word → Word} (hx : IsPolyTime x)
    (hi : IsPolyTime i) (hj : IsPolyTime j)
    (u v : Word → Point ℕ)
    (hu : u = (fun s => .orig (i s).length) ∨ u = (fun s => .first (i s).length) ∨
      u = (fun s => .second (i s).length) ∨ ∃ k, u = fun _ => .guard k)
    (hv : v = (fun s => .orig (j s).length) ∨ v = (fun s => .first (j s).length) ∨
      v = (fun s => .second (j s).length) ∨ ∃ k, v = fun _ => .guard k)
    (left right : Point ℕ → Vertex ℕ)
    (hl : left = Sum.inl ∨ left = Sum.inr) (hr : right = Sum.inl ∨ right = Sum.inr) :
    IsPolyTime fun s => delimit (bitEncode (edge (adjacent (x s)) (left (u s)) (right (v s)))) := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp only [edge]
  · exact polyConst _
  · convert polyIte (polyCell hx hi hj u v hu hv)
      (polyConst (delimit (bitEncode true))) (polyConst (delimit (bitEncode false))) using 2 with s
    cases link (adjacent (x s)) (u s) (v s) <;> rfl
  · exact polyConst _
  · exact polyConst _

private def emitRow (x : Word) (u : Vertex ℕ) : Word :=
  delimit (emitVertices (countBits x).length fun v => delimit (bitEncode (edge (adjacent x) u v)))

private theorem polyRow {x i : Word → Word} {u : Word → Point ℕ}
    (hx : IsPolyTime x) (hi : IsPolyTime i)
    (hu : u = (fun s => .orig (i s).length) ∨ u = (fun s => .first (i s).length) ∨
      u = (fun s => .second (i s).length) ∨ ∃ k, u = fun _ => .guard k)
    (left : Point ℕ → Vertex ℕ) (hl : left = Sum.inl ∨ left = Sum.inr) :
    IsPolyTime fun s => emitRow (x s) (left (u s)) := by
  have hc : IsPolyTime countBits := polyScan _ _ _
  apply (polyVertices (f := fun s v =>
    delimit (bitEncode (edge (adjacent (x s)) (left (u s)) v))) (hx.comp hc) ?_ ?_).comp polyDelimit
  · intro tag right ht hr
    apply polyEdgeRaw (polyFirstFrame.comp hx) (polyFirstFrame.comp hi) polyAfterFrame
      (fun s => u (firstFrame s)) (fun s => tag (afterFrame s).length) ?_ ?_ left right hl hr
    · rcases hu with rfl | rfl | rfl | ⟨k, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))
    · rcases ht with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  · intro right hr k
    exact polyEdgeRaw hx hi (polyConst []) u (fun _ => .guard k) hu
      (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))) left right hl hr

private def graphTarget (x : Word) : PartialOrderDimensionInstance :=
  target (fun i j : Fin (countBits x).length => adjacent x i.val j.val)

private theorem emitRow_eq (x : Word) (u : Vertex (Fin (countBits x).length)) :
    emitRow x (fromFin u) =
      delimit (bitEncode (List.ofFn fun j =>
        edge (fun i j : Fin (countBits x).length => adjacent x i.val j.val) u
          ((vertexIndex (countBits x).length).symm j))) := by
  rw [emitRow, emitVertices_eq, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  congr 1
  simp only [List.flatMap_def, List.map_ofFn, edge_fromFin, Function.comp_def]

private theorem polyGraphTarget : IsPolyTime fun x : Word => bitEncode (graphTarget x) := by
  have hc : IsPolyTime countBits := polyScan _ _ _
  have hrows : IsPolyTime fun x : Word => emitVertices (countBits x).length (emitRow x) := by
    apply polyVertices hc
    · intro tag side ht hs
      apply polyRow (u := fun s => tag (afterFrame s).length)
        polyFirstFrame polyAfterFrame _ side hs
      rcases ht with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro side hs k
      exact polyRow (polyDecode polyEncode) (polyConst [])
        (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))) side hs
  have hbound : IsPolyTime fun x : Word => bitEncode ((countBits x).length + 5) := by
    have input := polyAppend hc (polyConst (List.replicate 5 true))
    have binary : IsPolyTime fun w : Word => bitEncode w.length := by
      apply Host.isPolyTime_reduction (c := UnaryNat.component false)
        (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
        (start := .emit .hv) (done := .done) (Equiv.refl Bool)
        _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
      intro w
      obtain ⟨v, S, run, out, -⟩ := UnaryNat.run_raw w.length [] false
        (Function.update (fun _ => []) .A (w.map fun _ => EmitSS.U))
        (by simp [TM2Program.cnt]) rfl rfl rfl rfl
      exact ⟨v, S, by simpa using run, by simpa using out⟩
    simpa only [Function.comp_def, List.length_append, List.length_replicate]
      using input.comp binary
  convert polyPack hrows hbound using 2 with x
  rw [graphTarget, emitVertices_eq]
  change delimit (bitEncode (target _).1) ++ _ = _
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp only [target, List.flatMap_def, List.map_ofFn, emitRow_eq, Function.comp_def]

private theorem graphTarget_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    partialOrderDimensionDec (bitEncode (graphTarget (encodeE n es))) =
      col3Dec (encodeE n es) := by
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [partialOrderDimensionDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hb]
  unfold graphTarget
  have hcount : (countBits (encodeE n es)).length = n := by
    rw [countBits_encodeE, List.length_replicate]
  generalize hm : (countBits (encodeE n es)).length = m
  rw [hcount] at hm
  subst m
  let A (i j : Fin n) := adjacent (encodeE n es) i.val j.val
  change WellFormed (target A) ∧ PartialOrderDimensionFeasible (target A) ↔ _
  rw [and_iff_right (wellFormed_target A)]
  have hadj (i j : Fin n) : A i j ↔ (edgeGraph n es).Adj i j := by
    simp [A, adjacent, edgeGraph, SimpleGraph.fromRel_adj, hit_encodeE, Fin.ext_iff]
  constructor
  · intro h
    have symm (i j : Fin n) : A i j = A j i :=
      Bool.eq_iff_iff.mpr ⟨fun h => (hadj _ _).mpr ((hadj _ _).mp h).symm,
        fun h => (hadj _ _).mpr ((hadj _ _).mp h).symm⟩
    have irr (i : Fin n) : A i i = false := by simp [A, adjacent]
    obtain ⟨c, hc⟩ := color_of_feasible symm irr h
    exact ⟨⟨c, fun h => hc _ _ ((hadj _ _).mpr h)⟩⟩
  · rintro ⟨c⟩
    exact feasible_of_color (fun i j h => c.valid ((hadj i j).mp h))

/-- **SAT reduces to PARTIAL ORDER DIMENSION.** The reduction is polynomial-time and preserves the
decision on every bit string.

Garey and Johnson (1979), [OPEN7], for the question; Yannakakis (1982) for hardness already when the
dimension bound $K$ equals $3$, as recorded by Felsner, Mustaţă and Pergel (2017), §1. -/
public theorem satDec_polyManyOneRed_partialOrderDimension :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partialOrderDimensionDec := by
  refine ⟨(fun x => bitEncode (graphTarget x)) ∘ reduceCol,
    isPolyTime_reduceCol.comp polyGraphTarget, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, graphTarget_correct n es]
  exact fun e he => ⟨(hb e he).1, (hb e he).2.1⟩

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension
