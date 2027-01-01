/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EdgeTypeTransport
public import MathlibExt.Probability.PercolationLocality.TiltedTransport
public import MathlibExt.Probability.PercolationLocality.MarkedAutomorphisms

/-! # Local balance of finite directed marked types -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped ENNReal

variable {V W U A B : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable [G.LocallyFinite] [H.LocallyFinite]

/-- **Neighbour balance for a local type.** At the root, count outgoing edges of the reference
pinned-ball type, and compare with incoming edges of the same type, each weighted by the score of
the mark from the root $o$ to its neighbour. Balance means that the two sums are equal.

Source: Local definition for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
def TypeBalance (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A) (o : V)
    (score : A → ℝ≥0∞) (K : SimpleGraph U) (t : U → U → A) (a b : U) (r : ℕ) : Prop :=
  (∑ z : G.neighborSet o, typeIndicator K t a b r G m o z) =
    ∑ z : G.neighborSet o, typeIndicator K t a b r G m z o * score (m o z)

/-- **Balance is local.** A match out to radius $r+1$ in two connected locally finite marked
graphs transfers balance at the root for every radius-$r$ directed type and every mark score.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem typeBalance_of_match {m : V → V → A} {s : W → W → A} {o : V} {p : W} {r : ℕ}
    (hc : G.Connected) (hd : H.Connected) (matchR : MarkedBallMatch G H m s o p (r + 1))
    (score : A → ℝ≥0∞) (K : SimpleGraph U) (t : U → U → A) (a b : U)
    (hb : TypeBalance H s p score K t a b r) : TypeBalance G m o score K t a b r := by
  obtain ⟨e, he, hm⟩ := matchR
  have hr : 1 ≤ r + 1 := by omega
  let f := neighborBallEquiv hr e he
  let X : {z // G.dist o z ≤ r + 1} := ⟨o, by simp⟩
  have heX : (e X).val = p := he
  let I := typeIndicator K t a b r G m
  let J := typeIndicator K t a b r H s
  have compare (z : G.neighborSet o) : I o z = J p (f z) ∧ I z o = J (f z) p ∧
      m o z = s p (f z) := by
    let Y := neighborInBall hr z
    have hy : G.dist o Y.val + r ≤ r + 1 := by
      have hz : G.dist o Y.val ≤ 1 := G.dist_le z.property.toWalk
      omega
    have hx : G.dist o X.val + r ≤ r + 1 := by simp [X]
    have hout := typeIndicator_eq (recentered_pinMatch hc hd e he hm Y X hy) K t a b
    have hin := typeIndicator_eq (recentered_pinMatch hc hd e he hm X Y hx) K t a b
    have hmark := hm X Y
    rw [heX] at hout hin hmark
    exact ⟨hout, hin, hmark⟩
  calc (∑ z : G.neighborSet o, I o z) = ∑ z : H.neighborSet p, J p z :=
         Fintype.sum_equiv f _ _ fun z => (compare z).1
       _ = ∑ z : H.neighborSet p, J z p * score (s p z) := hb
       _ = _ := (Fintype.sum_equiv f _ _ (fun z =>
         congrArg₂ (· * ·) (compare z).2.1 (congrArg score (compare z).2.2))).symm

private theorem sum_on_neighbors (o : V) (f : V → ℝ≥0∞) (h : ∀ y, ¬G.Adj o y → f y = 0) :
    ∑' y, f y = ∑ z : G.neighborSet o, f z := by
  classical
  have hind : (G.neighborSet o).indicator f = f := Set.indicator_eq_self.mpr
    (fun y hy => of_not_not (fun hn => hy (h y hn)))
  calc ∑' y, f y = ∑' z : G.neighborSet o, f z := by rw [tsum_subtype, hind]
       _ = _ := tsum_fintype _

/-- **Modular weights balance every finite marked edge type.** In a connected locally finite
graph with a transitive group of automorphisms preserving the input marks, any observation
preserved by that group has balanced directed type counts when its edge scores are the modular
weights $\Delta(o,z)$ of the group.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem neighbor_type_mass_transport (hc : G.Connected) (base : V → V → B)
    (ht : MarkTransitive G base) (m : V → V → A)
    (hinv : ∀ (g : markedAut G base) x y, m (g • x) (g • y) = m x y)
    (o : V) (K : SimpleGraph U) (t : U → U → A) (a b : U) (r : ℕ) :
    (∑ z : G.neighborSet o, typeIndicator K t a b r G m o z) =
      ∑ z : G.neighborSet o, typeIndicator K t a b r G m z o *
        ENNReal.ofReal (modularRatio (markedAut G base) o z) := by
  classical
  let I := typeIndicator K t a b r G m
  let F (x y : V) := if G.Adj x y then I x y else 0
  have hF (g : markedAut G base) (x y : V) : F (g • x) (g • y) = F x y := by
    let e := markedAutIso G base g
    have hT := typeIndicator_eq (pinMatch_of_iso e (fun z w => (hinv g z w).symm) y x r) K t a b
    change (if G.Adj (e x) (e y) then I (e x) (e y) else 0) = F x y
    simp only [F, e.map_rel_iff]; rw [show I (e x) (e y) = I x y from hT.symm]
  have h := tilted_mass_transport (markedAut G base) (exists_markedAut_smul G base ht)
    (finite_markedAut_suborbit G base hc) F hF o
  rw [sum_on_neighbors (G := G) o _ (fun y hy => ite_eq_right hy),
    sum_on_neighbors (G := G) o _ (fun y hy => by
      simp [F, show ¬G.Adj y o from fun h' => hy h'.symm])] at h
  calc (∑ z : G.neighborSet o, I o z) = ∑ z : G.neighborSet o, F o z :=
         Finset.sum_congr rfl fun z _ => (ite_eq_left z.property).symm
       _ = _ := h
       _ = _ := Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·)
         (show F z o = I z o from ite_eq_left z.property.symm) rfl

/-- **Balance for a prescribed edge score.** If a score on marks agrees with $\Delta(o,z)$ on
adjacent pairs, each directed type has equal outgoing count and score-weighted incoming count.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem typeBalance_of_modular (hc : G.Connected) (base : V → V → B)
    (ht : MarkTransitive G base) (m : V → V → A) (score : A → ℝ≥0∞)
    (hinv : ∀ (g : markedAut G base) x y, m (g • x) (g • y) = m x y)
    (hscore : ∀ x y, G.Adj x y →
      score (m x y) = ENNReal.ofReal (modularRatio (markedAut G base) x y))
    (o : V) (K : SimpleGraph U) (t : U → U → A) (a b : U) (r : ℕ) :
    TypeBalance G m o score K t a b r := by
  exact (neighbor_type_mass_transport hc base ht m hinv o K t a b r).trans
    (Finset.sum_congr rfl (fun z _ => congrArg (_ * ·) (hscore o z z.property).symm))

end MathlibExt.Probability.PercolationLocality
