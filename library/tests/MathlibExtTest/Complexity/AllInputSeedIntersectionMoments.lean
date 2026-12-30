/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AllInputSeedIntersectionMoments
public meta import MathlibExt.Complexity.AllInputSeedIntersectionMoments

open SeedIntersect
private def m (_ : Bool) := 1
example : (∑ T : Tables 2 m,(common T).card.choose 1)=2 := (histogram 2 m 1).1.trans (by decide)
example : (∑ T : Tables 2 (fun _ : Empty => 0),(common T).card.choose 2)=1 :=
  (histogram 2 (fun _ : Empty => 0) 2).1.trans (by decide)
