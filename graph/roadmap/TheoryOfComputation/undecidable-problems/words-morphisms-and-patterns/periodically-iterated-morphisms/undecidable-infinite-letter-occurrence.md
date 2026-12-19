# Undecidability of infinite letter occurrence in a PD0L word

Given a PD0L system $(\Gamma,H,s)$ and $b\in\Gamma$, no algorithm decides whether infinitely many positions of the generated word $H^\omega(s)$ carry $b$. This already holds for productive systems with only non-erasing morphisms.

For the infinite binary output used in the halting reduction, the PD0L simulation has infinitely many occurrences of $1$ if the output contains even one $1$, and none otherwise. Thus the same simulation distinguishes halting from non-halting for this question as for ordinary occurrence; it does not identify the two questions on arbitrary PD0L words.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting on input 2 for Fractran programs](fractran-halting-on-two.md)
- [Signaling Fractran halting with an infinite binary output](fractran-halting-signal.md)
- [Transferring the digit 1 from Fractran output to a PD0L word](transfer-of-the-output-digit-one.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Theorem 4.15(ii) and its proof, using Definition 4.3.
