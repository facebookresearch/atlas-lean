/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Forcing
public import MathlibExt.Analysis.PDE.NeumannTestSteps

/-!
# Variational equations of the adjoint limit

Use the cell identities and strong convergence of sampled tests to identify the
gradient and backward rate slots. The middle equation is integrated by parts
before passing to the limit so that no bound on a middle L² rate is needed.
-/

open Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ} {S : Set (E 3 × ℝ)} {ψ : E 3 × ℝ → ℝ}

/-- Pair a vector of cylinder fields with the spatial gradient of a smooth test. -/
@[expose] public def gradPair (g : Fin 3 → SpaceTimeL2 Ω T) (h : IsSpaceTimeTestFunction S ψ) :=
  ∑ j, ⟪g j, jointD Ω T h (EuclideanSpace.single j 1, 0)⟫

/-- Spatial gradient identity against smooth tests supported inside the cylinder. -/
@[expose] public def WeakGrad (u : SpaceTimeL2 Ω T) (g : Fin 3 → SpaceTimeL2 Ω T) : Prop :=
  ∀ ψ (h : IsSpaceTimeTestFunction (cylinder Ω T) ψ) (j : Fin 3),
    ⟪u, jointD Ω T h (EuclideanSpace.single j 1, 0)⟫ = -⟪g j, joint Ω T h⟫

/-- Weak backward time derivative with zero terminal value. -/
@[expose] public def Backward (u v : SpaceTimeL2 Ω T) : Prop :=
  ∀ ψ (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ),
    ⟪u, jointD Ω T h (0, 1)⟫ = ⟪v, joint Ω T h⟫

/-- Neumann variational identity with rate `v`, spatial gradient `g`, and force `F`.
The scalar `a` multiplies the diffusion and force terms. -/
@[expose] public def Elliptic (a : ℝ) (v : SpaceTimeL2 Ω T)
    (g : Fin 3 → SpaceTimeL2 Ω T) (F : SpaceTimeL2 Ω T) : Prop :=
  ∀ ψ (h : IsSpaceTimeTestFunction univ ψ),
    ⟪v, joint Ω T h⟫ + a * gradPair g h = a * ⟪F, joint Ω T h⟫

/-- Heat equation tested up to the terminal time with a prescribed terminal value. -/
@[expose] public def Heat (a : ℝ) (u : SpaceTimeL2 Ω T) (g : Fin 3 → SpaceTimeL2 Ω T)
    (F : SpaceTimeL2 Ω T) (z : ScalarL2 Ω) : Prop :=
  ∀ ψ (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ),
    ⟪u, jointD Ω T h (0, 1)⟫ + a * gradPair g h =
      a * ⟪F, joint Ω T h⟫ + ⟪z, test Ω (section_test h T)⟫

/-- Adjoint equations for cylinder L² fields with two backward rates. -/
public structure Equations (D : Data Ω T) (w : Fields Ω T) : Prop where
  /-- First gradient identity. -/
  dp : WeakGrad w.p w.dp
  /-- Middle gradient identity. -/
  dq : WeakGrad w.q w.dq
  /-- Third gradient identity. -/
  dr : WeakGrad w.r w.dr
  /-- First backward rate and terminal condition. -/
  vp : Backward w.p w.vp
  /-- Third backward rate and terminal condition. -/
  vr : Backward w.r w.vr
  /-- First Neumann equation. -/
  p : Elliptic D.a w.vp w.dp (D.forceP w.p w.q w.r)
  /-- Third Neumann equation. -/
  r : Elliptic 1 w.vr w.dr (D.forceR w.p w.q w.r)
  /-- Middle equation incorporating the terminal datum. -/
  q : Heat D.b w.q w.dq (D.forceQ w.p w.q w.r w.vp w.vr) D.terminal

variable {D : Data Ω T} {L : Filter ℕ} [L.NeBot] {R : ℕ → Run D} {w : Fields Ω T}
  {Y : Node Ω → ScalarL2 Ω} {G : Node Ω → Grad Ω}
  {u v F : SpaceTimeL2 Ω T} {g : Fin 3 → SpaceTimeL2 Ω T}
  {f : ℕ → SpaceTimeL2 Ω T} {a : ℝ}
  (hΩ : Bornology.IsBounded Ω) (hm : Tendsto (fun i => (R i).grid.h) L (𝓝 0))

include hΩ hm

private theorem spatial (hy : ComponentLimit L R Y G u g)
    (hg : ∀ i k, HasGradient (Y ((R i).x (k + 1))) (G ((R i).x (k + 1)))) :
    WeakGrad u g := by
  intro ψ h j
  refine tendsto_nhds_unique (hy.current (tendsto_sample_partial hΩ hm h j))
    (((hy.gradient j (tendsto_sample hΩ hm h)).neg).congr' (.of_forall fun i => ?_))
  exact ((R i).grid.spatial_identity h (fun k => Y ((R i).x (k + 1)))
    (fun k => G ((R i).x (k + 1))) (fun k _ => hg i k) j).symm

private theorem time (hy : ComponentLimit L R Y G u g)
    (hv : Against L (fun i => (R i).rate Y) v) (hz : Y D.start = 0) :
    Backward u v := by
  intro ψ h
  refine tendsto_nhds_unique (Against.fixed hy.current (jointD Ω T h (0, 1)))
    ((hv (tendsto_sample hΩ hm h)).congr' (.of_forall fun i => ?_))
  simpa only [(R i).scheme.initial, hz, inner_zero_left, add_zero] using!
    ((R i).grid.rate_identity h (fun k => Y ((R i).x k))).symm

omit [L.NeBot] in
private theorem diffusion (hy : ComponentLimit L R Y G u g)
    (h : IsSpaceTimeTestFunction S ψ) :
    Tendsto (fun i => ∑ j, ⟪(R i).current (fun x => G x j),
      (R i).grid.piece (fun k => testGrad Ω (section_test h ((R i).grid.time k)) j)⟫)
        L (𝓝 (gradPair g h)) :=
  tendsto_finsetSum _ fun j _ => hy.gradient j (tendsto_sample_partial hΩ hm h j)

private theorem outer (hy : ComponentLimit L R Y G u g)
    (hv : Against L (fun i => (R i).rate Y) v) (hf : Against L f F)
    (hs : ∀ i k, k < (R i).grid.count →
      IsStep (a * (R i).grid.h) (Y ((R i).x k)) ((R i).grid.average k (f i))
        (Y ((R i).x (k + 1))) (G ((R i).x (k + 1)))) : Elliptic a v g F := by
  intro ψ h
  have ht := tendsto_sample hΩ hm h
  refine tendsto_nhds_unique ((hv ht).add ((diffusion hΩ hm hy h).const_mul a))
    (((hf ht).const_mul a).congr' (.of_forall fun i => ?_))
  exact ((R i).grid.step_identity h a (fun k => Y ((R i).x k))
    (fun k => G ((R i).x (k + 1))) (f i) (hs i)).symm

omit hm in
/-- On a bounded spatial set, every simultaneous limit of the refining trajectories
along a nontrivial filter satisfies all the variational adjoint equations. -/
public theorem Limits.equations (hw : Limits L R w) : Equations D w := by
  refine ⟨spatial hΩ hw.mesh hw.p (fun i k => ((R i).scheme.step k).p.weak),
    spatial hΩ hw.mesh hw.q (fun i k => ((R i).scheme.step k).q.weak),
    spatial hΩ hw.mesh hw.r (fun i k => ((R i).scheme.step k).r.weak),
    time hΩ hw.mesh hw.p hw.vp rfl, time hΩ hw.mesh hw.r hw.vr rfl,
    outer hΩ hw.mesh hw.p hw.vp hw.forceP (fun i => (R i).stepP),
    outer hΩ hw.mesh hw.r hw.vr hw.forceR (fun i => (R i).stepR), ?_⟩
  intro ψ h
  refine tendsto_nhds_unique ((Against.fixed hw.q.current (jointD Ω T h (0, 1))).add
    ((diffusion hΩ hw.mesh hw.q h).const_mul D.b))
    ((((hw.forceQ (tendsto_sample hΩ hw.mesh h)).const_mul D.b).add
      (tendsto_const_nhds (x := ⟪D.terminal, test Ω (section_test h T)⟫))).congr'
        (.of_forall fun i => ?_))
  let r := R i
  have hs := r.grid.step_identity h D.b (fun k => (r.x k).q)
    (fun k => (r.x (k + 1)).dq)
    (D.forceQ (r.old Node.p) (r.old Node.q) (r.old Node.r) (r.rate Node.p) (r.rate Node.r))
    r.stepQ
  have ht := r.grid.rate_identity h (fun k => (r.x k).q)
  rw [r.scheme.initial] at ht
  unfold Run.current
  dsimp only
  rw [← hs, ht, add_right_comm]
  rfl

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
