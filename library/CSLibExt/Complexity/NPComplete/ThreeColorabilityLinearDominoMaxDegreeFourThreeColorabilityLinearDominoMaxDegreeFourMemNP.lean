/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFourDefs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Three-colorability of linear domino graphs of maximum degree four

`threeColorabilityLinearDominoMaxDegreeFour_mem_NP` augments the fixed three-color verifier
with searches for forbidden configurations among the endpoints of the input edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open FixedKColorability (fixedKColorabilityDec fixedKColorabilityDec_mem_NP)

section Helpers

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp isPolyTime_fst

-- A test can read the edge list and a fixed number of binary vertex labels from its input.
-- The fixed-color verifier already rejects inputs that fail to decode.
private def Test {n : ℕ} (P : Edges → (Fin n → ℕ) → Prop) : Prop :=
  ∀ (E : Bits → Bits) (v : Fin n → Bits → Bits), IsPolyTime E → (∀ j, IsPolyTime (v j)) →
    ∃ b : Bits → Bool, IsPolyTime b ∧ ∀ s es, bitDecode (E s) = some es →
      (b s = true ↔ P es (fun j => decodeNat (v j s)))

variable {n : ℕ} {P Q : List (ℕ × ℕ) → (Fin n → ℕ) → Prop}

private theorem Test.conj (hp : Test P) (hq : Test Q) :
    Test (fun es f => P es f ∧ Q es f) := by
  intro E v hE hv
  obtain ⟨b, hb, eb⟩ := hp E v hE hv
  obtain ⟨c, hc, ec⟩ := hq E v hE hv
  exact ⟨_, IsPolyTime.combine Bool.and hb hc, fun s es h =>
    by rw [Bool.and_eq_true, eb s es h, ec s es h]⟩

private theorem Test.neg (hp : Test P) : Test (fun es f => ¬ P es f) := by
  intro E v hE hv
  obtain ⟨b, hb, eb⟩ := hp E v hE hv
  exact ⟨_, polyNotB hb, fun s es h => by simp [← eb s es h]⟩

private theorem testConst (p : Prop) : Test (fun _ (_ : Fin n → ℕ) => p) := by
  classical
  intro E _ hE _
  exact ⟨_, IsPolyTime.combine (fun _ _ => decide p) (polyHead hE) (polyHead hE),
    fun _ _ _ => decide_eq_true_iff⟩

private theorem testAll {m : ℕ} (R : Fin m → Edges → (Fin n → ℕ) → Prop)
    (h : ∀ j, Test (R j)) : Test (fun es f => ∀ j, R j es f) := by
  induction m with
  | zero => simpa using (testConst (n := n) True)
  | succ m ih =>
    simp only [Fin.forall_fin_succ]
    exact (h 0).conj (ih (fun j => R j.succ) (fun j => h j.succ))

private theorem testEq (j k : Fin n) : Test (fun _ f => f j = f k) := by
  intro E v _ hv
  exact ⟨_, polyNatEq (hv j) (hv k), fun _ _ _ => decide_eq_true_iff⟩

private def linked (es : Edges) (x y : ℕ) : Prop :=
  x ≠ y ∧ ((x, y) ∈ es ∨ (y, x) ∈ es)

private theorem testLinked (j k : Fin n) : Test (fun es f => linked es (f j) (f k)) := by
  apply (testEq j k).neg.conj
  intro E v hE hv
  let matchPair (s b : Bits) (a c : Fin n) :=
    decide (decodeNat (v a s) = decodeNat (firstFrame b)) &&
    decide (decodeNat (v c s) = decodeNat (afterFrame b))
  have hp (a c : Fin n) : IsPolyTime fun s => matchPair (firstFrame s) (afterFrame s) a c :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp (hv a)) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp (hv c)) (polyAfterFrame.comp polyAfterFrame))
  refine ⟨_, polyAnyF (P := fun s b => matchPair s b j k || matchPair s b k j)
    (IsPolyTime.combine Bool.or (hp j k) (hp k j)) polyId hE, ?_⟩
  intro s es h
  let x := decodeNat (v j s)
  let y := decodeNat (v k s)
  rw [anyF_decode (Q := fun e => decide ((x, y) = e ∨ (y, x) = e)) h ?_]
  · simp [List.any_eq_true, and_or_left, exists_or, x, y]
  · rintro b ⟨u, w⟩ hb
    obtain ⟨hu, hw⟩ := decode_pair_fields hb
    have eu : decodeNat (firstFrame b) = u := Option.some.inj hu
    have ew : decodeNat (afterFrame b) = w := Option.some.inj hw
    simp [matchPair, eu, ew, x, y, Prod.mk.injEq]

private def active (es : Edges) (x : ℕ) : Prop :=
  ∃ e ∈ es, x = e.1 ∨ x = e.2

-- Bind one vertex by scanning the list, trying both endpoints of each edge.
private theorem bindVertex {R : Edges → (Fin (n + 1) → ℕ) → Prop} (hr : Test R) :
    Test (fun es (f : Fin n → ℕ) => ∃ x, active es x ∧ R es (Fin.cons x f)) := by
  classical
  intro E v hE hv
  have step (g : Bits → Bits) (hg : IsPolyTime g) :
      ∃ b : Bits → Bool, IsPolyTime b ∧ ∀ s es, bitDecode (E (firstFrame s)) = some es →
        (b s = true ↔ R es (Fin.cons (decodeNat (g (afterFrame s)))
          (fun j => decodeNat (v j (firstFrame s))))) := by
    let u : Fin (n + 1) → Bits → Bits :=
      Fin.cons (g ∘ afterFrame) (fun j => v j ∘ firstFrame)
    have hu : ∀ j, IsPolyTime (u j) := by
      rw [Fin.forall_fin_succ]
      exact ⟨polyAfterFrame.comp hg, fun j => by
        simp only [u, Fin.cons_succ]
        exact polyFirstFrame.comp (hv j)⟩
    obtain ⟨b, hb, eb⟩ := hr _ u (polyFirstFrame.comp hE) hu
    refine ⟨b, hb, fun s es h => (eb s es h).trans ?_⟩
    suffices (fun j => decodeNat (u j s)) = Fin.cons (decodeNat (g (afterFrame s)))
        (fun j => decodeNat (v j (firstFrame s))) by rw [this]
    funext j
    cases j using Fin.cases <;> simp [u]
  obtain ⟨b, hb, eb⟩ := step _ polyFirstFrame
  obtain ⟨c, hc, ec⟩ := step _ polyAfterFrame
  let loop (s t : Bits) := b (delimit s ++ t) || c (delimit s ++ t)
  have hl : IsPolyTime fun s => loop (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp (IsPolyTime.combine Bool.or hb hc)
  refine ⟨_, polyAnyF (P := loop) hl polyId hE, ?_⟩
  intro s es h
  let A (x : ℕ) := R es (Fin.cons x (fun j => decodeNat (v j s)))
  rw [anyF_decode (Q := fun e => decide (A e.1 ∨ A e.2)) h ?_]
  · simp only [List.any_eq_true, decide_eq_true_eq]
    change (∃ e ∈ es, A e.1 ∨ A e.2) ↔ ∃ x, active es x ∧ A x
    unfold active
    grind
  · rintro t ⟨x, y⟩ ht
    obtain ⟨hx, hy⟩ := decode_pair_fields ht
    have ex : decodeNat (firstFrame t) = x := Option.some.inj hx
    have ey : decodeNat (afterFrame t) = y := Option.some.inj hy
    have hd : bitDecode (E (firstFrame (delimit s ++ t))) = some es := by simpa using h
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [loop, id_eq, Bool.or_eq_true, eb _ es hd, ec _ es hd, firstFrame_delimit,
      afterFrame_delimit, ex, ey, A]

private def occurs (R : Edges → (Fin n → ℕ) → Prop) (es : Edges) : Prop :=
  ∃ f, (∀ j, active es (f j)) ∧ R es f

private theorem testOccurs (h : Test P) :
    Test (fun es (_ : Fin 0 → ℕ) => occurs P es) := by
  induction n with
  | zero =>
    have he (es : Edges) (f : Fin 0 → ℕ) : occurs P es ↔ P es f := by
      constructor
      · rintro ⟨g, -, hg⟩
        exact Subsingleton.elim g f ▸ hg
      · exact fun hf => ⟨f, fun j => Fin.elim0 j, hf⟩
    have eq : (fun es (_ : Fin 0 → ℕ) => occurs P es) = P := by
      funext es f
      exact propext (he es f)
    rw [eq]
    exact h
  | succ n ih =>
    simp only [occurs, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    have ht := ih (bindVertex h)
    unfold occurs at ht
    convert ht using 1
    funext es _
    apply propext
    grind

private def pattern (H : SimpleGraph (Fin n)) (induced : Prop)
    (es : Edges) (f : Fin n → ℕ) : Prop :=
  Function.Injective f ∧ ∀ j k, (H.Adj j k → linked es (f j) (f k)) ∧
    (induced → linked es (f j) (f k) → H.Adj j k)

private theorem Test.imp (hp : Test P) (hq : Test Q) :
    Test (fun es f => P es f → Q es f) := by
  simpa only [not_and, not_not] using (hp.conj hq.neg).neg

private theorem testPattern (H : SimpleGraph (Fin n)) (induced : Prop) :
    Test (pattern H induced) := by
  unfold pattern Function.Injective
  apply Test.conj
  · exact testAll _ fun j => testAll _ fun k => (testEq j k).imp (testConst (j = k))
  · exact testAll _ fun j => testAll _ fun k =>
      ((testConst (H.Adj j k)).imp (testLinked j k)).conj
        ((testConst induced).imp ((testLinked j k).imp (testConst (H.Adj j k))))

private theorem adj_linked (i : GraphColoringInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ linked i.2.1 u.val v.val := by
  change (u ≠ v ∧ _) ↔ _
  simp only [linked, ne_eq, Fin.val_inj]

-- Each pattern vertex has a neighbor, so no isolated input vertex is needed in a copy.
private theorem pattern_iff {i : GraphColoringInstance} (hi : GraphColoring.WellFormed i)
    (H : SimpleGraph (Fin n)) (hn : ∀ j, ∃ k, H.Adj j k) (induced : Prop) :
    occurs (pattern H induced) i.2.1 ↔
      ∃ f : Fin n → Fin i.1, Function.Injective f ∧ ∀ j k,
        (H.Adj j k → (Graph i).Adj (f j) (f k)) ∧
        (induced → (Graph i).Adj (f j) (f k) → H.Adj j k) := by
  constructor
  · rintro ⟨f, ha, hf, h⟩
    have bound (j : Fin n) : f j < i.1 := by
      obtain ⟨e, he, h₁ | h₂⟩ := ha j
      · exact h₁.symm ▸ (hi.2 e he).1
      · exact h₂.symm ▸ (hi.2 e he).2.1
    refine ⟨fun j => ⟨f j, bound j⟩, fun _ _ he => hf (congrArg Fin.val he), fun j k => ?_⟩
    simp only [adj_linked]
    exact h j k
  · rintro ⟨f, hf, h⟩
    refine ⟨fun j => (f j).val, ?_, Fin.val_injective.comp hf, ?_⟩
    · intro j
      obtain ⟨k, hk⟩ := hn j
      rcases ((adj_linked i _ _).mp ((h j k).1 hk)).2 with he | he
      · exact ⟨_, he, Or.inl rfl⟩
      · exact ⟨_, he, Or.inr rfl⟩
    · simpa only [adj_linked] using h

private theorem induced_iff {i : GraphColoringInstance} (hi : GraphColoring.WellFormed i)
    (H : SimpleGraph (Fin n)) (hn : ∀ j, ∃ k, H.Adj j k) :
    occurs (pattern H True) i.2.1 ↔ H.IsIndContained (Graph i) := by
  rw [pattern_iff hi H hn]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨⟨⟨f, hf⟩, fun {j k} => ⟨(h j k).2 trivial, (h j k).1⟩⟩⟩
  · rintro ⟨f⟩
    exact ⟨f, f.injective, fun _ _ => ⟨f.map_adj_iff.mpr, fun _ => f.map_adj_iff.mp⟩⟩

private theorem degree_iff {i : GraphColoringInstance} (hi : GraphColoring.WellFormed i) :
    ¬ occurs (pattern (SimpleGraph.starGraph (0 : Fin 6)) False) i.2.1 ↔
      ∀ v : Fin i.1, ((Graph i).neighborSet v).ncard ≤ 4 := by
  classical
  rw [pattern_iff hi _ (by simp only [SimpleGraph.starGraph_adj]; decide)]
  constructor
  · intro h v
    by_contra! hcard
    obtain ⟨g⟩ : Nonempty (Fin 5 ↪ (Graph i).neighborSet v) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
        exact hcard)
    let u (j : Fin 5) := (g j).val
    have ha (j : Fin 5) : (Graph i).Adj v (u j) := (g j).property
    apply h
    refine ⟨Fin.cons v u, Fin.cons_injective_of_injective ?_
      (Subtype.val_injective.comp g.injective), fun j k => ⟨?_, False.elim⟩⟩
    · rintro ⟨j, hj⟩
      exact (ha j).ne hj.symm
    · have hc (a : Fin 6) (hne : a ≠ 0) : (Graph i).Adj v
          ((Fin.cons v u : Fin 6 → Fin i.1) a) := by
        obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
        simpa using ha b
      rw [SimpleGraph.starGraph_adj]
      rintro ⟨hne, rfl | rfl⟩
      · exact hc k (Ne.symm hne)
      · exact (hc j hne).symm
  · rintro h ⟨f, hf, he⟩
    let g : Fin 5 → (Graph i).neighborSet (f 0) := fun j =>
      ⟨f j.succ, (he 0 j.succ).1 (SimpleGraph.starGraph_center_adj (Ne.symm j.succ_ne_zero))⟩
    have hg : Function.Injective g := fun _ _ e =>
      Fin.succ_injective _ (hf (congrArg Subtype.val e))
    have hc := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard] at hc
    exact (by decide : ¬ 5 ≤ 4) (hc.trans (h _))

private def restrictions (es : Edges) : Prop :=
  ¬ occurs (pattern (SimpleGraph.starGraph (0 : Fin 4)) True) es ∧
  ¬ occurs (pattern ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) True) es ∧
  ¬ occurs (pattern (SimpleGraph.starGraph (0 : Fin 6)) False) es

private theorem testRestrictions : Test (fun es (_ : Fin 0 → ℕ) => restrictions es) :=
  (testOccurs (testPattern _ _)).neg.conj
    ((testOccurs (testPattern _ _)).neg.conj (testOccurs (testPattern _ _)).neg)

private theorem wellFormed_iff (i : GraphColoringInstance) :
    WellFormed i ↔ FixedKColorability.WellFormed 3 i ∧ restrictions i.2.1 := by
  unfold WellFormed FixedKColorability.WellFormed restrictions
  by_cases hi : GraphColoring.WellFormed i
  · rw [induced_iff hi _ (by simp only [SimpleGraph.starGraph_adj]; decide),
      induced_iff hi _ (by simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj]; decide),
      degree_iff hi, and_assoc]
  · simp [hi]

private theorem filter_exists :
    ∃ b : Bits → Bool, IsPolyTime b ∧ ∀ x,
      threeColorabilityLinearDominoMaxDegreeFourDec x = (fixedKColorabilityDec 3 x && b x) := by
  classical
  obtain ⟨b, hb, eb⟩ := testRestrictions _ (fun _ => id)
    (polyAfterFrame.comp polyFirstFrame) (fun _ => polyId)
  refine ⟨b, hb, fun x => ?_⟩
  unfold threeColorabilityLinearDominoMaxDegreeFourDec fixedKColorabilityDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    have he := (decode_pair_fields (decode_pair_fields hd).2).1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      wellFormed_iff, eb x i.2.1 he]
    exact and_right_comm

end Helpers

/-- **3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4 belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityLinearDominoMaxDegreeFour_mem_NP :
    threeColorabilityLinearDominoMaxDegreeFourDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨p, R, hR, h⟩ := fixedKColorabilityDec_mem_NP 3
  obtain ⟨b, hb, eb⟩ := filter_exists
  refine ⟨p, _, polyCombinePair hR (isPolyTime_fst.comp hb), fun x => ?_⟩
  rw [eb, Bool.and_eq_true, h x]
  simp only [Function.comp_apply, Bool.and_eq_true, ← exists_and_right, and_assoc]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour
