/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCI

/-!
# Tests for ALCI concepts

On the domain `Bool`, with one role name relating `false` to `true`: the inverse role relates
`true` to `false`, the existential restriction along the inverse holds at `true`, and the inverse
of the inverse is interpreted as the role name. In every interpretation the role name and its
inverse have converse relations, an ALC concept keeps its interpretation as an ALCI concept, and
an ALCI concept is an ALCQIO concept without nominals.
-/

namespace CSLibExtTest.Logics.Modal.ALCI

open Cslib Cslib.Logic.Modal Cslib.Logic.Modal.ALCI
open scoped Cslib.Logic

-- The ALC interpretation on `Bool` whose one role relates `false` to `true` and whose concept
-- name `b` holds exactly at `b`.
private abbrev I₀ : ALC.Interpretation.{0, 0, 0, 0} Bool Unit Empty where
  Domain := Bool
  nonempty_domain := ⟨true⟩
  modal := { r := fun _ w ws => w = false ∧ ws PUnit.unit = true, v := fun w b => w = b }
  individual := Empty.elim

-- The inverse `s⁻` relates `true` to `false`.
example : roleRelation I₀ (.inv ()) (true : Bool) false := by
  rw [roleRelation_inv]
  exact ⟨rfl, rfl⟩

-- `true` satisfies `∃s⁻.false`.
example : Satisfies (model I₀) (true : Bool) (d⟨ALCQIO.Role.inv ()⟩(.atom false)) := by
  rw [satisfies_diamond_iff]
  refine ⟨false, ?_, ?_⟩
  · rw [roleRelation_inv]
    exact ⟨rfl, rfl⟩
  · show (model I₀).v false false
    rw [model_v]

-- The inverse of `s⁻` is interpreted as `s`.
example : roleRelation I₀ (ALCQIO.Role.inv ()).inverse (false : Bool) true ↔
    roleRelation I₀ (.inv ()) (true : Bool) false :=
  roleRelation_inverse I₀ (.inv ()) false true

-- In every ALC interpretation, the role name and its inverse have converse relations in the model.
example (I : ALC.Interpretation.{0, 0, 0, 0} Bool Unit Empty) :
    (model I).toFrame.DiagonalInverse (ALCQIO.Role.name ()) (ALCQIO.Role.inv ()) :=
  inferInstance

-- `∃s.true` holds at `false` both as an ALC concept and as an ALCI concept.
example : Satisfies (model I₀) (false : Bool) (ofALC (d⟨()⟩(.atom true))) ↔
    Satisfies I₀.modal (false : Bool) (d⟨()⟩(.atom true)) :=
  satisfies_ofALC I₀ _ false

-- `∃s⁻.false` is an ALCQIO concept without nominals.
example : (toALCQIO (Individual := Empty)
    (d⟨ALCQIO.Role.inv ()⟩(.atom false) : Concept Bool Unit)).IsALCQI :=
  isALCQI_toALCQIO _

end CSLibExtTest.Logics.Modal.ALCI
