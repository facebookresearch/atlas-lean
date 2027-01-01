/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.Basic
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Stabilizers
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.OrbitReturn

/-!
# The bounds for chains are computable

The bound for chains in rank `n` is a computable function, if the bounds for chains in smaller ranks
and for the size of a representative are computable.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open Rep MetaMathlibExt.FreeGroupOrbit.Internal

variable {α : Type} [Primcodable α] {n : ℕ}

private theorem pa {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg
private theorem pm {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg
private theorem pe {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrec₂_pow.comp hf hg
private theorem p_aff {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => affineBound n (f a) (g a) := (primrec_affineBound n).comp hf hg

set_option hygiene false in
-- Primitive recursive bounds.
local macro "prec" : tactic => `(tactic| repeat with_reducible first
  | assumption
  | exact Primrec.const _
  | apply p_clsB | apply p_offB | apply p_legB | apply p_winB | apply p_illB | apply p_yngB
  | apply p_imgB | apply p_endB | apply p_innB | apply p_cntB | apply p_kickB | apply p_levB
  | apply p_runB | apply p_linkB | apply p_youB | apply p_dfcB | apply p_fstB | apply p_ynsB
  | apply p_endLinkB | apply p_snkB | apply p_sndB | apply p_awyB | apply p_mtgB
  | apply p_snkD | apply p_mlkB | apply p_radB | apply p_vtxB | apply p_redB | apply p_crrB
  | apply p_stbB | apply p_rstB | apply p_aff | apply pa | apply pm | apply pe)

variable {N M K B L R Q S D Y κ : α → ℕ} (hN : Primrec N) (hM : Primrec M) (hK : Primrec K)
  (hB : Primrec B) (hL : Primrec L) (hR : Primrec R) (hQ : Primrec Q) (hS : Primrec S)
  (hD : Primrec D) (hY : Primrec Y) (hκ : Primrec κ)

include hN

include hκ in
private theorem p_clsB : Primrec fun a => clsB (N a) (κ a) := by unfold clsB; prec
include hR in
private theorem p_offB : Primrec fun a => offB (N a) (R a) := by unfold offB; prec
include hR hS in
private theorem p_legB : Primrec fun a => legB n (N a) (S a) (R a) := by unfold legB; prec
include hR in
private theorem p_winB : Primrec fun a => winB n (N a) (R a) := by unfold winB; prec
private theorem p_illB : Primrec fun a => illB (N a) := by unfold illB; prec
include hK in
private theorem p_yngB : Primrec fun a => yngB (N a) (K a) := by unfold yngB; prec
include hM hK in
private theorem p_imgB : Primrec fun a => imgB (N a) (M a) (K a) := by unfold imgB; prec
include hM hY in
private theorem p_endB : Primrec fun a => endB (N a) (M a) (Y a) := by unfold endB; prec
include hM hK in
private theorem p_innB : Primrec fun a => innB n (N a) (M a) (K a) := by unfold innB; prec
include hM hK in
private theorem p_cntB : Primrec fun a => cntB n (N a) (M a) (K a) := by unfold cntB; prec
include hM hK in
private theorem p_kickB : Primrec fun a => kickB n (N a) (M a) (K a) := by unfold kickB; prec

include hM hB hL in
private theorem p_levB : Primrec fun a => levB n (N a) (M a) (B a) (L a) := by
  have h1 : Primrec fun a => imgB (N a) (M a) 0 + B a := by prec
  have h2 : Primrec fun p : α × ℕ × ℕ => imgB (N p.1) (M p.1) (kickB n (N p.1) (M p.1) p.2.2) +
      kickB n (N p.1) (M p.1) p.2.2 := by
    have hN' : Primrec fun p : α × ℕ × ℕ => N p.1 := hN.comp Primrec.fst
    have hM' : Primrec fun p : α × ℕ × ℕ => M p.1 := hM.comp Primrec.fst
    have hK' : Primrec fun p : α × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
    prec
  refine (Primrec.nat_rec' hL h1 h2.to₂).of_eq fun a => ?_
  generalize L a = l
  induction l with
  | zero => rfl
  | succ l ih => rw [levB, ← ih]

include hM hB in
private theorem p_runB : Primrec fun a => runB n (N a) (M a) (B a) := by unfold runB; prec
include hM hB in
private theorem p_linkB : Primrec fun a => linkB n (N a) (M a) (B a) := by unfold linkB; prec

include hM hB hL in
private theorem p_youB : Primrec fun a => youB (N a) (M a) (B a) (L a) := by
  have h2 : Primrec fun p : α × ℕ × ℕ => 2 * N p.1 + M p.1 * (4 * N p.1 + (N p.1 + 1) * p.2.2) +
      B p.1 := by
    have hN' : Primrec fun p : α × ℕ × ℕ => N p.1 := hN.comp Primrec.fst
    have hM' : Primrec fun p : α × ℕ × ℕ => M p.1 := hM.comp Primrec.fst
    have hB' : Primrec fun p : α × ℕ × ℕ => B p.1 := hB.comp Primrec.fst
    have hK' : Primrec fun p : α × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
    prec
  refine (Primrec.nat_rec' hL hB h2.to₂).of_eq fun a => ?_
  generalize L a = l
  induction l with
  | zero => rfl
  | succ l ih => rw [youB, ← ih]

include hR hQ in
private theorem p_dfcB : Primrec fun a => dfcB (N a) (R a) (Q a) := by unfold dfcB; prec
include hR hQ in
private theorem p_fstB : Primrec fun a => fstB (N a) (R a) (Q a) := by unfold fstB; prec
include hR hQ hM in
private theorem p_ynsB : Primrec fun a => ynsB (N a) (R a) (Q a) (M a) := by unfold ynsB; prec
include hR hQ hM hD in
private theorem p_endLinkB : Primrec fun a => endLinkB n (N a) (R a) (Q a) (M a) (D a) := by
  unfold endLinkB; prec
include hR hQ in
private theorem p_snkB : Primrec fun a => snkB (N a) (R a) (Q a) := by unfold snkB; prec
include hR hQ in
private theorem p_sndB : Primrec fun a => sndB (N a) (R a) (Q a) := by unfold sndB; prec
include hR hQ in
private theorem p_awyB : Primrec fun a => awyB (N a) (R a) (Q a) := by unfold awyB; prec
include hR hQ hM in
private theorem p_mtgB : Primrec fun a => mtgB n (N a) (R a) (Q a) (M a) := by
  have h1 : Primrec fun a => R a + N a + Q a := by prec
  have h2 : Primrec fun a => (2 * n + 1) ^ (N a + Q a) * N a := by prec
  have h3 := p_ynsB hN hM hR hQ
  have h4 := p_awyB hN hR hQ
  have h5 := p_sndB hN hR hQ
  have h6 : Primrec fun a => 4 * N a + (N a + 1) * ynsB (N a) (R a) (Q a) (M a) :=
    pa (pm (Primrec.const _) hN) (pm (pa hN (Primrec.const _)) h3)
  have h7 : Primrec fun a => 2 * (M a + (2 * n + 1) ^ (N a + Q a) * N a) + 1 :=
    pa (pm (Primrec.const _) (pa hM h2)) (Primrec.const _)
  have h8 : Primrec fun a => 4 * (N a + (R a + N a + Q a)) + awyB (N a) (R a) (Q a) :=
    pa (pm (Primrec.const _) (pa hN h1)) h4
  have h9 : Primrec fun a => 2 * (N a + (N a + 1) * (N a + (R a + N a + Q a) +
      sndB (N a) (R a) (Q a))) :=
    pm (Primrec.const _) (pa hN (pm (pa hN (Primrec.const _)) (pa (pa hN h1) h5)))
  have h10 := pa (pm (Primrec.const 2) hN) (pm h7 h6)
  have h11 := pm (pa hN (Primrec.const 1)) (pa (pm (Primrec.const 2) hN)
    (pa (pm (Primrec.const 2) h10) h8))
  exact (pa h9 (pa (pa h11 h4) h3)).of_eq fun a => by rw [mtgB]
include hR hQ hM in
private theorem p_snkD : Primrec fun a => snkD n (N a) (R a) (Q a) (M a) := by unfold snkD; prec
include hR hQ hM in
private theorem p_mlkB : Primrec fun a => mlkB n (N a) (R a) (Q a) (M a) := by unfold mlkB; prec
include hR in
private theorem p_radB : Primrec fun a => radB (N a) (R a) := by unfold radB; prec
include hR in
private theorem p_vtxB : Primrec fun a => vtxB n (N a) (R a) := by unfold vtxB; prec
include hR hK in
private theorem p_redB : Primrec fun a => redB n (N a) (R a) (K a) := by unfold redB; prec
private theorem p_crrB : Primrec fun a => crrB (N a) := by unfold crrB; prec
private theorem p_stbB : Primrec fun a => stbB (N a) := by unfold stbB; prec
include hD in
private theorem p_rstB : Primrec fun a => rstB (N a) (D a) := by unfold rstB; prec

omit hN in
private theorem chn_aux {F : (ℕ × ℕ) × ℕ → ℕ} {G : ℕ × ℕ → ℕ} {E : ℕ → ℕ} (hF : Computable F)
    (hG : Computable G) (hE : Computable E) : Computable fun L => F ((E L, L), G (E L, L)) :=
  hF.comp ((hE.pair Computable.id).pair (hG.comp (hE.pair Computable.id)))

omit hN in
-- The bound for chains is computable if `K` and `E` are.
public theorem computable_chnB (n : ℕ) {K E : ℕ → ℕ} (hK : Computable K) (hE : Computable E) :
    Computable fun L => chnB K n (E L) L := by
  -- in terms of the pair of the two arguments
  have hN : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hL : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hR : Primrec fun p : ℕ × ℕ => p.1 + p.2 := pa hN hL
  have hV : Primrec fun p : ℕ × ℕ => vtxB n p.1 (p.1 + p.2) := p_vtxB hN hR
  have hr : Primrec fun p : ℕ × ℕ => rstB p.1 (vtxB n p.1 (p.1 + p.2)) := p_rstB hN hV
  have h1 : Primrec fun p : ℕ × ℕ => stbB p.1 := p_stbB hN
  have h2 : Primrec fun p : ℕ × ℕ =>
      vtxB n p.1 (p.1 + p.2) + (p.1 + 2) * crrB p.1 + crrB p.1 := by prec
  have h3 : Computable fun p : ℕ × ℕ => vlkB K p.1 (vtxB n p.1 (p.1 + p.2)) := by
    unfold vlkB
    exact Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (hK.comp hr.to_comp)
        h1.to_comp)
      h2.to_comp
  have h4 : Primrec fun p : (ℕ × ℕ) × ℕ => redB n p.1.1 (p.1.1 + p.1.2) p.2 := by
    have hN' : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
    have hR' : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 + p.1.2 := hR.comp Primrec.fst
    have hK' : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 := Primrec.snd
    prec
  exact chn_aux h4.to_comp h3 hE

end MetaMathlibExt.FreeSplitting.Internal
