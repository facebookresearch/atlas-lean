# TRAINING A 3-NODE NEURAL NETWORK is NP-complete

The TRAINING A 3-NODE NEURAL NETWORK decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a set of training examples on `n` inputs. Question: do there exist linear threshold functions `f₁, f₂, f₃` for the nodes `N₁, N₂, N₃` such that the network produces outputs consistent with the training set?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRAINING A 3-NODE NEURAL NETWORK belongs to NP](training-three-node-neural-network-mem-n.md), and [SAT reduces to TRAINING A 3-NODE NEURAL NETWORK](sat-dec-poly-many-one-red-training-three.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The TRAINING A 3-NODE NEURAL NETWORK decision problem](training-three-node-neural-network-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRAINING A 3-NODE NEURAL NETWORK belongs to NP](training-three-node-neural-network-mem-n.md)
- [SAT reduces to TRAINING A 3-NODE NEURAL NETWORK](sat-dec-poly-many-one-red-training-three.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. L. Blum and R. L. Rivest, "Training a 3-node neural network is NP-complete", Neural Networks 5(1) (1992), 117-127, doi:10.1016/S0893-6080(05)80010-3.
- conference version in *Advances in Neural Information Processing Systems 1* (NIPS 1988), 494-501 (problem TRAINING A 3-NODE NEURAL NETWORK and its Theorem).
