/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ContigReadDepthMultiplicity

/-!
# Examples of depth-based multiplicity estimation

The two arrangements in a length-six genome put their copies at different positions. Their
average depths coincide even though their replicon counts and within-replicon multiplicities
differ.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.ContigReadDepthMultiplicity

open Domains.Biology.ComputationalBiology.ContigReadDepthMultiplicity
open Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity

-- For one length-two read there are six start positions: four hits on the two pooled bases.
example : (∑ x : Fin 6, contigDepth 2 (fun _ : Fin 1 => x) (![0, 3] : Fin 2 → Fin 6)) = 4 := by
  decide

-- Three reads of length two on six bases give single-copy mean depth one.
example : meanCollapsedDepth 3 2 1 2 (fun _ => (![0, 3] : Fin 2 → Fin 6)) = 2 := by
  have h := meanCollapsedDepth_eq (N := 3) (show 2 ≤ 6 by decide) 1 2
    (fun _ => (![0, 3] : Fin 2 → Fin 6))
  convert h using 1
  norm_num

example : meanCollapsedDepth 3 2 1 2 (fun _ => (![0, 3] : Fin 2 → Fin 6)) =
    meanCollapsedDepth 3 2 2 1 (fun r _ => (![1, 5] : Fin 2 → Fin 6) r) :=
  meanCollapsedDepth_eq_of_copyProduct_eq (by decide) (by decide) _ _

end DomainsTest.Biology.ComputationalBiology.ContigReadDepthMultiplicity
