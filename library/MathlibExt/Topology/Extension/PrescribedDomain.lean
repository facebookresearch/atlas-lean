/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Extension.LimitLocus
import Mathlib.Tactic

/-! # Which sets are exact continuous-extension domains? -/

public noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped NNReal

namespace ExtensionDomain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "trace(" A "," x ")" => Filter.comap (Subtype.val : A → _) (nhds x)

/-- **Kuratowski extension and the exact test for intermediate domains.**

Suppose $f:A\to Y$ is continuous, $Y$ is completely metrizable and $\overline A$ is
$G_\delta$ in the ambient space. The limit locus is a $G_\delta$ between $A$ and its
closure. On any intermediate set $A\subseteq S\subseteq\overline A$, a continuous
extension exists if and only if $S$ is contained in that locus. In particular taking $S$
to be the entire locus gives a continuous extension to a $G_\delta$ set.

Source: For Polish ambient spaces the existence assertion is classical (Kuratowski), as
reported by C. B. Switzer, [*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2),
§1.1, Fact 1.6(1), p. 4. The exact intermediate-domain test is derived here. -/
theorem kuratowski [IsCompletelyMetrizableSpace Y] {A : Set X} (f : C(A, Y))
    (h : IsGδ (closure A)) :
    IsGδ (locus f) ∧ A ⊆ locus f ∧ locus f ⊆ closure A ∧
      ∀ (S : Set X) (i : A ⊆ S) (_ : S ⊆ closure A),
        (∃ g : C(S, Y), ∀ a, g (inclusion i a) = f a) ↔ S ⊆ locus f := by
  obtain ⟨af, F, _, old, largest⟩ := greatest f
  refine ⟨(delta f).2 h, af, fun _ hx ↦ hx.1, fun S i sub ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨g, eq⟩; obtain ⟨j, _⟩ := largest i sub g eq; exact j
  · intro j; exact ⟨⟨F ∘ inclusion j, F.continuous.comp (continuous_inclusion j)⟩, old⟩

/-- **Prescribing the exact limit locus with one fixed target.**

Let $G$ be a $G_\delta$ subset of a metrizable space and $A\subseteq G$ any subset. There
is a continuous map from $A$ into the countable product of nonnegative real half-lines
whose one-sided limit locus is exactly $\overline A\cap G$. In particular, for a prescribed
dense $A\subseteq G$, the locus is exactly $G$. The target does not depend on $A$, $G$ or
the ambient space.

Source: Realization derived here from Mathlib's `GδEmbedding.gδEmbedding` and its closed
range, for which Mathlib credits a proof attributed to A. Bernshteyn. C. B. Switzer,
[*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2), §1.1,
Fact 1.6(1), p. 4, gives the classical extension context, not this realization. -/
theorem realization [MetrizableSpace X] {A G : Set X} (hG : IsGδ G) (sub : A ⊆ G) :
    ∃ f : C(A, ℕ → ℝ≥0), locus f = closure A ∩ G := by
  let := metrizableSpaceMetric X
  obtain ⟨U, op, rfl⟩ := hG.eq_iInter_nat
  let k := GδEmbedding.gδEmbedding U; have embed := GδEmbedding.isClosedEmbedding_gδEmbedding op
  let f : C(A, ℕ → ℝ≥0) := ⟨fun a ↦ (k (inclusion sub a)).2,
    continuous_snd.comp (embed.continuous.comp (continuous_inclusion sub))⟩
  refine ⟨f, ?_⟩; ext x; constructor
  · rintro ⟨hx, v, lim⟩
    let := mem_closure_iff_comap_neBot.mp hx
    have pair : Tendsto (k ∘ inclusion sub) trace(A,x) (𝓝 (x, v)) := tendsto_comap.prodMk_nhds lim
    obtain ⟨w, e⟩ := embed.isClosed_range.mem_of_tendsto pair
      (Eventually.of_forall (fun a ↦ mem_range_self (inclusion sub a)))
    exact ⟨hx, (show w.val = x from congrArg Prod.fst e) ▸ w.prop⟩
  · rintro ⟨hx, hg⟩; let z : ↥(⋂ n, U n) := ⟨x, hg⟩
    have j : Tendsto (inclusion sub) trace(A,x) (𝓝 z) := by
      rw [nhds_subtype, tendsto_comap_iff]; exact tendsto_comap
    exact ⟨hx, (k z).2, ((continuous_snd.comp embed.continuous).tendsto z).comp j⟩

end ExtensionDomain
