/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.CanonicalOrderedPrefixPruning
public meta import MathlibExt.Complexity.CanonicalOrderedPrefixPruning

open PrefixPrune Trie
#guard prune (ask (ask (leaf true) (leaf true)) (leaf true)) == leaf true
#guard (run (prune (ask (leaf false) (ask (leaf true) (leaf true)))) (fun _ => true)).2 == 1
