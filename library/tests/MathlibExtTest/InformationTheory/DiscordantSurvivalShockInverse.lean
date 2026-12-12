/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiscordantSurvivalShockInverse
import Mathlib.Tactic

open Real Set InformationTheory

-- Unknown components matching these three discordance measurements must have
-- common survival 2/3 and smaller private survival 1/2.
example (a b s : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) (sp : 0<s) :
    let D := fun n : ℕ => (s*a)^n+(s*b)^n-2*(s*a*b)^n
    D 1=1/3 → D 2=17/72 → D 3=113/864 → s=2/3 ∧ min a b=1/2 := by
  intro D d₁ d₂ d₃
  let H := D 1/2; let K := D 2/2; let L := D 3/2; let t := K/(2*H)-H
  let J := t+sqrt ((3*H*t^2+3*H*K-2*H^3-L)/(3*H))
  let gap := sqrt (K-2*H*J-H^2); let u := H+J-gap; let v := H+J+gap
  have e := discordant_survival_shock_inverse a b s ha hb sp
  have es : u*v/J=s := e.2.2.2.2.2.1
  have ea : J/v=min a b := e.2.2.2.2.2.2.1
  norm_num [u,v,J,t,H,K,L,gap,d₁,d₂,d₃,sqrt_div] at es ea
  exact ⟨es.symm,ea.symm⟩
