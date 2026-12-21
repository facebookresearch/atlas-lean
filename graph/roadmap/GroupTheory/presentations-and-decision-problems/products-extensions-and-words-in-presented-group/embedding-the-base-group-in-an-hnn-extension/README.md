# Embedding the base group in an HNN extension

Let $G$ be a group, $A,B$ subgroups and $\varphi:A\to B$ an isomorphism. Adjoin a generator $t$ to $G$ with the relations $tat^{-1}=\varphi(a)$ for all $a\in A$, obtaining the HNN extension $E$. The canonical homomorphism $G\to E$ is injective; neither subgroup is required to be proper or nontrivial.

## Idea

Use the action on normal words. Acting on the empty word by a base-group element gives a word with that element at its head and no stable letters. This test distinguishes any two elements coming from the base.

Source: Mathlib, [HNNExtension.of_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/HNNExtension.lean#L599 "HNNExtension.of_injective").

## Statements

- [Injectivity of the original group map](base-injection.md) — `HNNExtension.of_injective`.
- [Maps out of an HNN extension are determined by the base group and stable letter](homomorphism-equality.md) — uses the embedded base group together with the stable letter to test equality of maps out of the extension.
