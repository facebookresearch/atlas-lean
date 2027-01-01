/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Limits

/-!
# The three adjoint forces on the cylinder

Apply the actual space-time coefficients to the reconstructed old values and use
the current backward rates for the first and third equations in the middle force.
The resulting fields have exactly the prescribed cell averages, and all three
pass to the limit against strongly converging tests.
-/

open Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ}

namespace Data

variable (D : Data Ω T)

/-- First force on space-time L² fields, with the outer difference multiplied by `-A`. -/
@[expose] public def forceP (p q r : SpaceTimeL2 Ω T) := q - D.A.act (p - r)

/-- Third force on space-time L² fields, with the outer difference multiplied by `A`. -/
@[expose] public def forceR (p q r : SpaceTimeL2 Ω T) := D.χ • q + D.A.act (p - r)

/-- Middle force with the positive Neumann operator on the third variable represented
by its force minus its backward rate. Both rate arguments point toward earlier times. -/
@[expose] public def forceQ (p q r vp vr : SpaceTimeL2 Ω T) :=
  D.source - vp + D.χ • (D.forceR p q r - vr) - D.B.act q - D.H.act p - D.J.act (p - r)

end Data

variable {D : Data Ω T} {L : Filter ℕ} {R : ℕ → Run D} {w : Fields Ω T}

namespace Run

variable (r : Run D)

/-- The cell averages of the first space-time force evaluated on the old fields drive
the first Neumann steps. -/
public theorem stepP (i : ℕ) (hi : i < r.grid.count) :
    IsStep (D.a * r.grid.h) (r.x i).p
      (r.grid.average i (D.forceP (r.old Node.p) (r.old Node.q) (r.old Node.r)))
      (r.x (i + 1)).p (r.x (i + 1)).dp := by
  simp only [Data.forceP, old, map_sub, Grid.piece_sub, Grid.average_piece _ hi,
    Multiplier.average_act_piece _ _ hi]
  exact (r.scheme.step i).p

/-- The cell averages of the third space-time force evaluated on the old fields drive
the third Neumann steps. -/
public theorem stepR (i : ℕ) (hi : i < r.grid.count) :
    IsStep (1 * r.grid.h) (r.x i).r
      (r.grid.average i (D.forceR (r.old Node.p) (r.old Node.q) (r.old Node.r)))
      (r.x (i + 1)).r (r.x (i + 1)).dr := by
  simp only [Data.forceR, old, map_add, map_smul, Grid.piece_sub, Grid.average_piece _ hi,
    Multiplier.average_act_piece _ _ hi, one_mul]
  exact (r.scheme.step i).r

/-- The cell averages of the middle force with old values and current rates drive
the middle Neumann steps. -/
public theorem stepQ (i : ℕ) (hi : i < r.grid.count) :
    IsStep (D.b * r.grid.h) (r.x i).q
      (r.grid.average i (D.forceQ (r.old Node.p) (r.old Node.q) (r.old Node.r)
        (r.rate Node.p) (r.rate Node.r)))
      (r.x (i + 1)).q (r.x (i + 1)).dq := by
  simp only [Data.forceQ, Data.forceR, old, rate, map_add, map_smul, map_sub, Grid.piece_sub,
    Grid.average_piece _ hi, Multiplier.average_act_piece _ _ hi]
  exact (r.scheme.step i).q

end Run

namespace Limits

/-- The first force converges against strongly varying tests at every simultaneous limit. -/
public theorem forceP (h : Limits L R w) :
    Against L (fun i => D.forceP ((R i).old Node.p) ((R i).old Node.q) ((R i).old Node.r))
      (D.forceP w.p w.q w.r) :=
  Against.sub h.q.old (Against.act (Against.sub h.p.old h.r.old) D.A)

/-- The third force converges against strongly varying tests at every simultaneous limit. -/
public theorem forceR (h : Limits L R w) :
    Against L (fun i => D.forceR ((R i).old Node.p) ((R i).old Node.q) ((R i).old Node.r))
      (D.forceR w.p w.q w.r) :=
  Against.add (Against.smul h.q.old D.χ) (Against.act (Against.sub h.p.old h.r.old) D.A)

/-- The middle force, including both rate terms, converges against strongly varying
tests at every simultaneous limit. -/
public theorem forceQ (h : Limits L R w) :
    Against L (fun i => D.forceQ ((R i).old Node.p) ((R i).old Node.q) ((R i).old Node.r)
      ((R i).rate Node.p) ((R i).rate Node.r)) (D.forceQ w.p w.q w.r w.vp w.vr) := by
  have hz : Against L (fun _ => D.source) D.source := against_of_tendsto tendsto_const_nhds
  intro z v hv
  exact Against.sub (Against.sub (Against.sub
    (Against.add (Against.sub hz h.vp) (Against.smul (Against.sub h.forceR h.vr) D.χ))
    (Against.act h.q.old D.B)) (Against.act h.p.old D.H))
    (Against.act (Against.sub h.p.old h.r.old) D.J) hv

end Limits

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
