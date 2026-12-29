/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Matching.SlotSpecificBranchChoice

/-!
# Rejected contracts under slot-specific priorities

A branch fills its slots in order. Each slot ranks the null option alongside the offers
to that branch whose agents have not taken an earlier slot. The slots may rank the same
offers differently.

Two properties concern the resulting choice function `branchChoiceFn`. Bilateral
substitutability preserves the rejection of an offer when a second offer is added,
provided neither offer's agent appears in the original menu. The two offers may name
the same agent. Irrelevance of rejected contracts says that adding an offer the branch
rejects leaves its entire chosen set unchanged.

## References

* [S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*,
  Theoretical Economics 11 (2016), 683–710, §2.2.1, Definition 3 and Lemma 1, p. 689,
  for bilateral substitutability. For irrelevance of rejected contracts see footnote 17,
  p. 688, and Appendix Lemma A.1 and Claim 1, pp. 699–700][kominers2016matching].
-/
