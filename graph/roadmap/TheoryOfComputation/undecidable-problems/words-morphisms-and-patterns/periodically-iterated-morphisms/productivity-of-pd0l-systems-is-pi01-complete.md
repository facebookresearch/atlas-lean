# Productivity of PD0L systems is Π⁰₁-complete

Deciding whether a PD0L system generates an infinite word is complete for the class $\Pi^0_1$ of the arithmetical hierarchy.

**Theorem (Endrullis and Hendriks).** The set of [PD0L systems](periodically-iterated-morphisms-pd0l-systems.md) that are productive, that is, whose generated word $H^\omega(s)$ is infinite, is [$\Pi^0_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-complete: it lies in $\Pi^0_1$, and every set in $\Pi^0_1$ reduces to it by a computable many-one reduction.

The input is a PD0L system, possibly erasing, in an effective coding.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The emptiness index set](../../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md): the definitions of many-one reduction and completeness.

## Proof depends on

- [Halting of a Fractran program started at 2 is Σ⁰₁-complete](fractran-halting-on-input-two-is-sigma01-complete.md)
- [An erasing PD0L system is productive exactly when a given Fractran program runs forever from 2](pd0l-systems-detect-fractran-halting.md)

## Remarks

The source's claims beyond the statement above. If every morphism $h_i$ of a PD0L system $(\Sigma, (h_0, \dots, h_{p-1}), w)$ maps all letters to words of one length $k_i$, the system is productive exactly when $\sigma(n) > n$ for all $n \ge |w|$, where $\sigma(0) = 0$ and $\sigma(n + 1) = \sigma(n) + k_i$ with $i \equiv n \pmod p$ (Proposition 1.8, p. 6).

## Sources

- J. Endrullis and D. Hendriks, "On periodically iterated morphisms", in *Proceedings of the Joint Meeting of the 23rd EACSL Annual Conference on Computer Science Logic and the 29th Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, ACM, 2014, pp. 1–10, doi:10.1145/2603088.2603152; read in arXiv:1207.2336v1: Theorem 3.6 (p. 16), with Lemma 3.5 (pp. 15–16), Proposition 2.3 (p. 10) and Remark 1.3 (p. 5), in the numbering of that version.
