# Undecidability of letter occurrence in a PD0L word

Given a PD0L system $(\Gamma,H,s)$ and a letter $b\in\Gamma$, no algorithm decides whether $b$ occurs at a position of the generated word $H^\omega(s)$. This remains undecidable under the promise that the system is productive and non-erasing: the word is infinite and no morphism in the cycle sends any letter to the empty word.

In the reduction, a Fractran program signals halting on input $2$ by switching its binary output from zeros to ones. The non-erasing PD0L simulation generates an infinite word containing the designated letter $1$ exactly when the simulated output contains $1$.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting on input 2 for Fractran programs](fractran-halting-on-two.md)
- [Signaling Fractran halting with an infinite binary output](fractran-halting-signal.md)
- [Transferring the digit 1 from Fractran output to a PD0L word](transfer-of-the-output-digit-one.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Theorem 4.15(i) and its proof; Definition 4.3 gives the non-erasing construction.
