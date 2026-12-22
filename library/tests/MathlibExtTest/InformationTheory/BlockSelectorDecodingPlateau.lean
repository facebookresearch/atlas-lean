/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlockSelectorDecodingPlateau

open InformationTheory Finset

-- Eight equiprobable messages but only four words: a fair copy/redraw selector gives
-- optimum success 5/16, independently of which redraw law the channel uses.
example (Q : PMF (Fin 4)) : IsGreatest {s : ℝ | ∃ (E : Fin 8 → PMF (Fin 4))
    (D : Fin 4 → PMF (Fin 8)), (∑ m,∑ y, ((1/2:ℝ)*((E m) y).toReal+
      (1/2:ℝ)*(Q y).toReal)*((D y) m).toReal)/8=s} (5/16) := by
  let t : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  have h := (block_selector_decoding_plateau (M := Fin 8) t Q).1
  norm_num only [t,Fintype.card_fin,Nat.cast_ofNat] at h
  rwa [show ((1/2:ℝ)*min 8 4+1/2)/8=5/16 by norm_num] at h
