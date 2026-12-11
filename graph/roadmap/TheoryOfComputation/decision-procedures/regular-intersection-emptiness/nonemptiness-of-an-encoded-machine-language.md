# Nonemptiness of the language of an encoded Turing machine is undecidable

Given the description $\langle M\rangle$ of a nondeterministic Turing machine, no algorithm decides whether $M$ accepts at least one input word. In Wolf’s notation the undecidable language is

$$
L_{\ne\varnothing}=\{\langle M\rangle : L(M)\ne\varnothing\},
$$

where $L(M)$ is the set of words accepted by $M$.

## Depends on

- [Encoded nondeterministic machines and their resource bounds](encoded-machines-and-resource-bounds.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Rice's theorem for languages](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-language.md)

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §2, opening of the proof of Theorem 1 (p. 3), citing Hopcroft and Ullman [9].
