# Nonemptiness for encoded nondeterministic Turing machines

Wolf takes as the starting problem for Theorems 1 and 2 the following language of machine descriptions:

$$
L_{\ne\varnothing}=\{\langle M\rangle : M\text{ is an NTM and }L(M)\ne\varnothing\}.
$$

Here $L(M)$ is the set of words accepted by the nondeterministic Turing machine $M$. The prerequisite is undecidability of this problem on machine descriptions.

## Depends on

- [Encoded nondeterministic machines and their resource bounds](encoded-machines-and-resource-bounds.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Give the undecidability proof for the fixed encoding of nondeterministic Turing machines: the input to the proposed decider is the description of $M$, and the tested property is acceptance of at least one input word. A proof in another machine model needs an effective translation preserving nonemptiness.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §2, opening of the proof of Theorem 1 (p. 3), citing Hopcroft and Ullman [9].
