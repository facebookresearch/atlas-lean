/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.RelativeRadicalSplitting

open NumberField MathlibExt.NumberTheory.SmoothNumberGaps

-- Choose one extension independently of P and apply the splitting result
-- at every prime where the two residue conditions hold.
example {K : Type} [Field K] [NumberField K] {z : 𝓞 K} {n d : ℕ} [NeZero n]
    (hn : n.Prime) (hz : IsPrimitiveRoot (z : K) n) (hd : ∀ b : K, b ^ n ≠ (d : K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      ∀ (P : Ideal (𝓞 K)) [P.IsMaximal], P ≠ ⊥ →
        IsPrimitiveRoot (Ideal.Quotient.mk P z) n → (d : 𝓞 K ⧸ P) ≠ 0 →
        (∃ b : 𝓞 K ⧸ P, b ^ n = (d : 𝓞 K ⧸ P)) →
        Fintype.card (P.primesOver (𝓞 L)) = n ∧
          ∀ Q : P.primesOver (𝓞 L), Ideal.absNorm Q.val = Ideal.absNorm P := by
  obtain ⟨L, _, _, _, _, hf, u, σ, hu, hσ⟩ := exists_radical_extension hn hz hd
  exact ⟨L, inferInstance, inferInstance, inferInstance, fun P _ =>
    splits_of_residue_power hf hu hσ P⟩
