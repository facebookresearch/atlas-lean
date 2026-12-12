# To Proof

Encode a tree derivation as a raw resolution proof by depth-first
postorder: the left encoding, then the right encoding with parent indices
shifted past the left part, then the resolve step joining the two roots.
Shared subtrees are unfolded rather than shared.
