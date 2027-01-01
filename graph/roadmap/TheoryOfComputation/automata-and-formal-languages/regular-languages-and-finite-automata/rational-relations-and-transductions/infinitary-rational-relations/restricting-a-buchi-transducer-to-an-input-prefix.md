# Restricting a Büchi transducer to the inputs with a given prefix

Let $\mathcal T=(K,\Sigma,\Gamma,\Delta,q_0,F)$ be a [Büchi transducer](infinitary-rational-relations-and-omega-rational.md) and $w\in\Sigma^*$ a finite word of length $\ell$. Let $\mathcal T_w$ be the Büchi transducer with the states $K\times\{0,\dots,\ell\}$, the initial state $(q_0,0)$, the accepting states $F\times\{\ell\}$, and a transition $((q,i),u,v,(q',i'))$ for every transition $(q,u,v,q')$ of $\mathcal T$ and every $i\le\ell$ such that the first $\min(|u|,\ell-i)$ letters of $u$ are the letters of $w$ at the positions $i+1,\dots,i+\min(|u|,\ell-i)$, with $i'=\min(i+|u|,\ell)$. Then

$$
R(\mathcal T_w)=R(\mathcal T)\cap\bigl(w\Sigma^\omega\times\Gamma^\omega\bigr),
$$

and $\mathcal T_w$ is computed from $\mathcal T$ and $w$. The second coordinate $i$ of a state counts the letters of $w$ already read, up to $\ell$.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)

## Proof depends on

None.

## Expansion

- Source check: compare with the product of a transducer and an automaton in the source below.

## Sources

- O. Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:10.1142/S0129054112400606, Section 4.2, for its use, as background. The construction in this form and its proof are derived here.
