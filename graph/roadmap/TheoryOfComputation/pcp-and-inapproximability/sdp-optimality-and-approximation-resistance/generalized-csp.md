# Generalized constraint satisfaction problems with payoff functions

Let $q>0$ and $k\ge 0$ be integers, and write $[q]=\{0,\ldots,q-1\}$. Fix a finite set $V$ of variables and a family of **payoff functions** $P_i:[q]^k\to[0,1]$ indexed by a finite set $\Lambda$.

A **generalized CSP instance** $\mathcal I$ is a probability distribution on $\Lambda\times V^k$. A constraint $(i,v)$ selects the payoff $P_i$ and an ordered tuple $v$ of variables, with repetitions allowed. For $k=0$ the only tuple is the empty tuple. If the constraint space is empty, there is no instance.

The [objective and its Max-$P$ specialization](generalized-csp-spec.md) use this same distribution. An assignment $x:V\to[q]$ has [expected payoff](value-eq-sum.md)

$$
\operatorname{val}_{\mathcal I}(x)=\mathbb E_{(i,v)\sim\mathcal I} P_i(x\circ v),
\qquad \operatorname{opt}(\mathcal I)=\max_x\operatorname{val}_{\mathcal I}(x).
$$

For [Max-$P$](value-of-max-p.md), a single predicate $P\subseteq[q]^k$ gives all the payoffs: a shift $a\in[q]^k$ indexes the function $y\mapsto 1_P(y+a)$, with addition coordinatewise modulo $q$.

## Sources

The definitions follow `Cslib.Complexity.CSP.PayoffInstance` and its [specification](generalized-csp-spec.md). The formalization cites:

- P. Raghavendra, "Optimal algorithms and inapproximability results for every CSP?", STOC (2008), §3.1, Definitions 3.1–3.2 (not read; unverified).
- P. Raghavendra, D. Steurer, "How to round any CSP", FOCS (2009), §1 (not read; unverified).
