/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelLeafBound

/-!
# A `9k - 8` leaf kernel for TBR distance

The algorithm uses fifteen reductions on split lists. Each successful step removes a
leaf. The counting argument distributes the cost of the leaves over the attachments of
an agreement forest; if no reduction applies, the resulting bound lets us reject a
large instance. The algorithm itself does not need to construct an agreement forest.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Complexity.PolynomialEncoding

def combined (ρ : Rule) : Rule :=
  (cherryRule.union chainRule).union
    (pendantRule.union (guardRule.union ((dropRule 1 doubleTest).union
      (forkRule.union (neighbourRule.union
        (isolatedRule.union (routeRule.union (reversalRule.union
          (loopRule.union (shadowRule.union (partnerRule.union ρ)))))))))))

theorem exists_drop {I : AbsInst} {P : LeafTest} {δ : ℕ} (hm : 3 ≤ I.m) (hk : δ ≤ I.k)
    {x : Fin I.m} (hx : P I x) : ∃ J, dropRule δ P I J := by
  obtain ⟨J, -, e, hd, hd'⟩ := exists_smaller I hm x
  exact ⟨{ J with k := I.k - δ }, Nat.sub_add_cancel hk, x, e, hx, hd, hd'⟩

theorem basic_of_irred {I : AbsInst} {ρ : Rule} (hi : ∀ J, ¬ combined ρ I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : BasicReduced I.T I.T' := by
  obtain ⟨ha, hb⟩ := no_basic_rules (I := I) hm (fun J hj => hi J (Or.inl hj))
  refine ⟨ha, hb, ?_, ?_, ?_, ?_⟩
  · intro L d x a b c h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := guardTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, d, a, b, c, h⟩
    exact hi J (.inr (.inr (.inl (.inl hj))))
  · intro L d x a b c h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := guardTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, d, a, b, c, h⟩
    exact hi J.exchange (.inr (.inr (.inl (.inr hj))))
  · intro a b c x h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := pendantTest) hm hk (x := x) ⟨a, b, c, h⟩
    exact hi J (.inr (.inl (.inl hj)))
  · intro a b c x h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := pendantTest) hm hk (x := x) ⟨a, b, c, h⟩
    exact hi J.exchange (.inr (.inl (.inr hj)))

theorem reduced_of_irred {I : AbsInst} {ρ : Rule} (hi : ∀ J, ¬ combined ρ I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : Reduced I.T I.T' := by
  refine ⟨basic_of_irred hi hm hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b c d h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := doubleTest) hm hk (x := x) ⟨a, b, c, d, h⟩
    exact hi J (.inr (.inr (.inr (.inl hj))))
  · intro L d x a b hl hc hp hf
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := forkTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, hl, d, a, b, hc, hp, hf⟩
    exact hi J (.inr (.inr (.inr (.inr (.inl (.inl hj))))))
  · intro L d x a b hl hc hp hf
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := forkTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, hl, d, a, b, hc, hp, hf⟩
    exact hi J.exchange (.inr (.inr (.inr (.inr (.inl (.inr hj))))))
  · intro x y h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := neighbourTest) hm (Nat.zero_le I.k)
      (x := x) ⟨y, h⟩
    exact hi J (.inr (.inr (.inr (.inr (.inr (.inl (.inl hj)))))))
  · intro x y h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := neighbourTest) hm (Nat.zero_le I.k)
      (x := x) ⟨y, h⟩
    exact hi J.exchange (.inr (.inr (.inr (.inr (.inr (.inl (.inr hj)))))))
  · intro x y z L h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := isolatedTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, h.left, y, z, h⟩
    exact hi J (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl hj))))))))
  · intro x y z L h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := isolatedTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, h.left, y, z, h⟩
    exact hi J.exchange (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr hj))))))))

theorem route_reduced_of_irred {I : AbsInst} {ρ : Rule} (hi : ∀ J, ¬ combined ρ I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : RouteReduced I.T I.T' := by
  refine ⟨reduced_of_irred hi hm hk, ?_, ?_⟩
  · intro x a b K L R h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := routeTest) hm hk (x := x) ⟨a, b, K, L, R, h⟩
    exact hi J (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl hj)))))))))
  · intro x a b K L R h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := routeTest) hm hk
      (x := x) ⟨a, b, K, L, R, h⟩
    exact hi J.exchange (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr hj)))))))))

theorem deep_of_irred {I : AbsInst} {ρ : Rule} (hi : ∀ J, ¬ combined ρ I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : DeepReduced I.T I.T' := by
  have he : ∀ J, ¬ reversalRule I J := fun J h => hi J
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  refine ⟨route_reduced_of_irred hi hm hk, ?_, ?_⟩
  · intro L d x a b hch hb hr
    have hL := (chain_facts hch).2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := reversalTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, hL, d, a, b, hch, hb, hr⟩
    exact he J (.inl hj)
  · intro L d x a b hch hb hr
    have hL := (chain_facts hch).2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := reversalTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, hL, d, a, b, hch, hb, hr⟩
    exact he J.exchange (.inr hj)

theorem tight_of_irred {I : AbsInst} {ρ : Rule} (hi : ∀ J, ¬ combined ρ I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : Tight I.T I.T' := by
  have he : ∀ J, ¬ loopRule I J := fun J h => hi J
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  refine ⟨deep_of_irred hi hm hk, ?_, ?_⟩
  · intro x d a b h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := loopTest) hm hk (x := x) ⟨d, a, b, h⟩
    exact he J (.inl hj)
  · intro x d a b h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := loopTest) hm hk (x := x) ⟨d, a, b, h⟩
    exact he J.exchange (.inr hj)

theorem no_shadows_of_irred {I : AbsInst} {ρ : Rule} (hi : ∀ J, ¬ combined ρ I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : NoShadows I.T I.T' := by
  have he : ∀ J, ¬ shadowRule I J := fun J h => hi J
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
  refine ⟨tight_of_irred hi hm hk, ?_, ?_⟩
  · intro L d x a b c h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := shadowTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, h.before, d, a, b, c, h⟩
    exact he J (.inl hj)
  · intro L d x a b c h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := shadowTest) hm (Nat.zero_le I.k)
      (x := x) ⟨L, h.before, d, a, b, c, h⟩
    exact he J.exchange (.inr hj)

theorem no_partners_of_irred {I : AbsInst} {ρ : Rule} (hi : ∀ J, ¬ combined ρ I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : NoPartners I.T I.T' := by
  have he : ∀ J, ¬ partnerRule I J := fun J h => hi J
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))
  refine ⟨no_shadows_of_irred hi hm hk, ?_, ?_⟩
  · intro x d a b y M N h
    obtain ⟨J, hj⟩ := exists_drop (I := I) (P := partnerTest) hm hk
      (x := x) ⟨d,a,b,y,M,N,h⟩
    exact he J (.inl hj)
  · intro x d a b y M N h
    obtain ⟨J, hj⟩ := exists_drop (I := I.exchange) (P := partnerTest) hm hk
      (x := x) ⟨d,a,b,y,M,N,h⟩
    exact he J.exchange (.inr hj)

theorem no_pockets_of_irred {I : AbsInst} {ρ : Rule}
    (hi : ∀ J, ¬ combined (pocketRule.union ρ) I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : NoPockets I.T I.T' := by
  have he : ∀ J, ¬ pocketRule I J := fun J h => hi J
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))))
  refine ⟨no_partners_of_irred hi hm hk, ?_, ?_⟩
  · intro x d a b y z h
    obtain ⟨J,hj⟩ := exists_drop (I := I) (P := pocketTest) hm hk (x := x) ⟨d,a,b,y,z,h⟩
    exact he J (.inl hj)
  · intro x d a b y z h
    obtain ⟨J,hj⟩ := exists_drop (I := I.exchange) (P := pocketTest) hm hk (x := x) ⟨d,a,b,y,z,h⟩
    exact he J.exchange (.inr hj)

def fullRule : Rule := combined (pocketRule.union rallyRule)

theorem no_rally_of_irred {I : AbsInst} (hi : ∀ J, ¬ fullRule I J)
    (hm : 3 ≤ I.m) (hk : 1 ≤ I.k) : NoRally I.T I.T' := by
  have he : ∀ J, ¬ rallyRule I J := by
    intro J h
    exact hi J (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))))))
  refine ⟨no_pockets_of_irred hi hm hk, ?_, ?_⟩
  · intro x d a b v K L R h
    obtain ⟨J,hj⟩ := exists_drop (I := I) (P := rallyTest) hm hk (x := x) ⟨d,a,b,v,K,L,R,h⟩
    exact he J (.inl hj)
  · intro x d a b v K L R h
    obtain ⟨J,hj⟩ := exists_drop (I := I.exchange) (P := rallyTest) hm hk
      (x := x) ⟨d,a,b,v,K,L,R,h⟩
    exact he J.exchange (.inr hj)

/- On a yes-instance with no available reduction, the input already meets the bound. -/
theorem kernel_bound : fullRule.KernelBound := by
  intro I hi hm
  by_cases hsmall : mafNumber I.T I.T' ≤ 1
  · exact le_max_of_le_left (small_irreducible_bound I (fun J hj => hi J (Or.inl hj)) hsmall)
  by_contra! hbig
  have hb := no_rally_of_irred hi (by omega) (by omega)
  have hx : 9 < Fintype.card (Fin I.m) := by rw [Fintype.card_fin]; omega
  obtain ⟨F, hf, he⟩ := optimal I.T I.T'
  have hbound := balanced_bound (by omega) hb.toReduced hf he (by
    intro C hC hn
    by_cases ht : C.card = 2
    · exact balanced_two hb.toBasicReduced (by omega) ht
    have hag := quartetsAgree_iff_pairsAgree.mp ((isAgreementForest_iff.mp hf).1 C hC)
    exact balanced_large hb hx (by omega) hag)
  rw [Fintype.card_fin] at hbound
  omega

theorem exists_rule : ∃ ρ : Rule, ρ.Sound ∧ ρ.KernelBound ∧ ∃ f, ρ.SImpl f := by
  obtain ⟨f₁, hf₁⟩ := cherryRule_simpl
  obtain ⟨f₂, hf₂⟩ := chainRule_simpl
  obtain ⟨hp, _, hf₃⟩ := pendantRule_both
  obtain ⟨hg, _, hf₄⟩ := guardRule_both
  obtain ⟨_, hf₅⟩ := doubleRule_simpl
  obtain ⟨hs₆, _, hf₆⟩ := forkRule_both
  obtain ⟨hs₇, _, hf₇⟩ := neighbourRule_both
  obtain ⟨hs₈, _, hf₈⟩ := isolatedRule_both
  obtain ⟨hs₉, _, hf₉⟩ := routeRule_both
  obtain ⟨hs₁₀, _, hf₁₀⟩ := reversalRule_both
  obtain ⟨hs₁₁, _, hf₁₁⟩ := loopRule_both
  obtain ⟨hs₁₂, _, hf₁₂⟩ := shadowRule_both
  obtain ⟨hs₁₃, _, hf₁₃⟩ := partnerRule_both
  obtain ⟨hs₁₄, _, hf₁₄⟩ := pocketRule_both
  obtain ⟨hs₁₅, _, hf₁₅⟩ := rallyRule_both
  have tailSound := hs₁₃.union (hs₁₄.union hs₁₅)
  have tailImpl := hf₁₃.union (hf₁₄.union hf₁₅)
  have hs' := hs₈.union (hs₉.union (hs₁₀.union (hs₁₁.union (hs₁₂.union tailSound))))
  have hf' := hf₈.union (hf₉.union (hf₁₀.union (hf₁₁.union (hf₁₂.union tailImpl))))
  exact ⟨fullRule, (cherryRule_sound.union chainRule_sound).union
    (hp.union (hg.union (doubleRule_sound.union (hs₆.union (hs₇.union hs'))))),
    kernel_bound, _, (hf₁.union hf₂).union
      (hf₃.union (hf₄.union (hf₅.union (hf₆.union (hf₇.union hf')))))⟩

end WantedExt.Biology.TBRKernelWanted.Kernel

namespace WantedExt.Biology.TBRKernelWanted

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MetaMathlibExt.ComplexityTheory
open Kernel

/-- **A `9k - 8` leaf kernel for TBR distance.** One polynomial-time algorithm, given two
unrooted binary phylogenetic trees on a common finite leaf set and `k ≥ 2`, either correctly
decides whether their TBR distance is at most `k`, or returns two such trees on a common new
leaf set and a parameter `k₁ ≤ k`, preserving the decision answer with at most `9 * k - 8`
leaves. The leaf bound uses the original parameter.

Finite leaf sets are numbered as `Fin m`; trees use the existing `TreeData` representation.
Polynomial time is measured in the canonical bitstring encodings of the input and tagged
output. Parameters are nonnegative integers represented by naturals; for `k ≥ 2`, natural
subtraction in `9 * k - 8` agrees with integer subtraction. No lower bound of two is imposed
on the output parameter or on either leaf count.

Source: Steven Kelk, Simone Linz and Ruben Meuwese, "Deep kernelization for the Tree
Bisection and Reconnection (TBR) distance in phylogenetics", Journal of Computer and System
Sciences 142 (2024), 103519, https://doi.org/10.1016/j.jcss.2024.103519;
Theorem 6, Section 4, in the numbering of arXiv:2206.04451. -/
public theorem tbr_kernelization :
    ∃ algorithm : TBRDistanceInstance → Bool × Bool × TBRDistanceInstance,
      IsPolyTime algorithm ∧
      ∀ (m : ℕ) (T T' : TreeData) (k : ℕ)
        (hT : IsPhyloTree m T) (hT' : IsPhyloTree m T'),
        2 ≤ k → KernelOutputCorrect hT hT' k (algorithm (m, T, T', k)) := by
  obtain ⟨ρ, hs, hb, f, hf⟩ := exists_rule
  obtain ⟨C⟩ := nonempty_converters
  exact ⟨alg C f, isPolyTime_alg C hf, fun m T T' k hT hT' hk =>
    alg_correct C hs hb hf k hT hT' hk⟩

end WantedExt.Biology.TBRKernelWanted
