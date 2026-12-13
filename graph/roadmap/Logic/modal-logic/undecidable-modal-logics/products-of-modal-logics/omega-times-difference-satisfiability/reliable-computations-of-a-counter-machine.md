# Reliable computations of a counter machine

Let $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ be a [counter machine](counter-machines-given-by-labelled-transitions.md). Two configurations $(q, v)$ and $(q', v')$ of $\mathcal M$ are *$\mathcal M$-consecutive*, written $(q, v) \xrightarrow{\mathcal M} (q', v')$, if there is an operation $\alpha \in \mathit{Op}_n$ with $(q, \alpha, q') \in \Delta$ such that, for every counter $i < n$:

- if $\alpha = i^{++}$, then $v'(i) = v(i) + 1$;
- if $\alpha = i^{--}$, then $v'(i) = v(i) - 1$;
- if $\alpha = i^{??}$, then $v'(i) = v(i) = 0$;
- if $\alpha$ is one of $j^{++}$, $j^{--}$ and $j^{??}$ for some counter $j \neq i$, then $v'(i) = v(i)$.

The page assumes that $v(i) - 1$ is subtraction in the integers. Since $v'(i)$ is a natural number, a decrement of counter $i$ is then possible only when $v(i) \geq 1$.

A *reliable computation* of $\mathcal M$ is a sequence $\langle (q_k, v_k) \in \mathrm{Conf}_{\mathcal M} : k < L\rangle$ of length $L$, where $1 \leq L \leq \omega$, such that

- $q_0 = q_{\mathsf{init}}$ and $v_0(i) = 0$ for every $i < n$;
- $(q_{k-1}, v_{k-1}) \xrightarrow{\mathcal M} (q_k, v_k)$ for every $k$ with $0 < k < L$;
- for every $k < L$, $q_k \in H$ exactly when $k + 1 = L$.

The computation is *terminating* if $L < \omega$, and *non-terminating* if $L = \omega$; a non-terminating computation never enters a halting state.

## Remarks

The thesis writes the last clause of the definition of $\mathcal M$-consecutive configurations with $v'(j) = v(j)$ for an operation on a counter $j \neq i$ (p. 105); the page reads it as $v'(i) = v(i)$, so that the counters not operated on keep their values, which is how the proof of its Lemma 8.12 uses the definition (p. 122). The page adds the assumption that the subtraction is in the integers, and the bound $L \geq 1$, as its first condition names $(q_0, v_0)$.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.1, p. 105, the definitions of $\mathcal M$-consecutive configurations, of reliable computations and of terminating computations; Section 8.3.1, pp. 121–122, the proof of Lemma 8.12.
