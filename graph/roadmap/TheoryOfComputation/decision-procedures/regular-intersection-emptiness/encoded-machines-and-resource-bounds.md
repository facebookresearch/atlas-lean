# Encoded nondeterministic machines and their resource bounds

Wolf writes $\langle M\rangle$ for the description of a nondeterministic Turing machine. The machine filters use words of the form

$$
\langle M\rangle\diamond x\diamond a^n,
$$

where $x$ is an input word, $a^n$ gives the bound in unary and $\diamond$ denotes the source’s dollar-sign separator. The bounds concern an accepting computation on that particular input: they count steps or distinct tape positions, not the length of the encoded machine.

## Depends on

None.

## Proof depends on

None.

## Expansion

Specify a concrete machine-description alphabet and encoding for $\langle M\rangle$, the accepting runs of the machine it describes, and the step and tape-position counts on a run. Definition 2 specifies the three fields but takes the machine encoding as given. Relate the accepted language of such a description to the recursively enumerable language it represents. For the logarithmic bound, account for the empty unary field included by the range $n\ge 0$ in the proof of Theorem 1.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §2, Definition 2, the paragraph before Theorem 1, and its proof (pp. 2–3).
