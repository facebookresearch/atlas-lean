# Finite-valued nondeterministic transducers

Consider a [finite transducer](rational-relations-and-transducers.md) that reads **exactly one** input letter on every transition. Its state set $Q$, input alphabet $\Sigma$ and output alphabet $\Gamma$ are finite and nonempty. It has an initial state $q_0$, accepting states $F\subseteq Q$, and for each $(q,\sigma)\in Q\times\Sigma$ a finite set of choices $(q',v)\in Q\times\Gamma^*$. A choice changes the state to $q'$ and appends $v$ to the output; $v$ may be empty. There is no transition on empty input and no extra output at the end.

The relation $L(T)$ consists of the pairs $(a,u)$ for which some run from $q_0$ reads all of $a$, concatenates its outputs to $u$, and ends in $F$. The transducer is *finite-valued* if there is a single $k\in\mathbb N$ such that, for every $a\in\Sigma^*$, at most $k$ distinct words $u$ satisfy $(a,u)\in L(T)$. The bound counts output words, not runs.

A transducer is *functional* if the bound $k=1$ works; inputs with no output are allowed. It is *unambiguous* if each input word has at most one accepting run, irrespective of its output.

## Depends on

- [Rational relations and transducers](rational-relations-and-transducers.md)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section II, Definitions 3–4 and the intervening run semantics; Section VI, explanation of unambiguity before Claim 21.
