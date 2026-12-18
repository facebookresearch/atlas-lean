# An alternating clock detects lockstep advancement

Let $t$ be a trajectory for a finite nonempty set of trace variables $V$, so $\varnothing\ne t(i)\subseteq V$ for every $i\in\mathbb N$. Assign a trace $\sigma_x$ to a variable $x\in V$, let $\dagger$ be an atomic proposition, and start all pointers at position zero. Under the asynchronous semantics along $t$, the formula $\mathbf G(\dagger_x\leftrightarrow\neg\mathbf X\dagger_x)$ holds exactly when $x\in t(i)$ for every $i\in\mathbb N$ and $\dagger$ changes truth value between positions $n$ and $n+1$ of $\sigma_x$ for every $n\in\mathbb N$. Here $\mathbf X$ means the next trajectory step and $\mathbf G$ requires its operand at every trajectory position.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)

## Proof depends on

None.

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", Electronic Proceedings in Theoretical Computer Science 454 (GandALF 2026), doi:10.4204/EPTCS.454.13, arXiv:2606.06091v2, Section 2.1, Remark 2, p. 187.
