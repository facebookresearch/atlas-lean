# Negation of Pyber's conjecture for finite simple groups, as a statement

There is no natural number $N$ such that
every nonabelian finite simple group $G$ that has a subset $S$ with $g s g^{-1} \in S$ and
$s^{-1} \in S$ for all $g \in G$ and $s \in S$, with $|S| > |G| / \log_2 |G|$ and with $S^2 \ne G$,
where $S^2 = \{st : s, t \in S\}$, has order $|G| \le N$.

O. Sheinfeld's unrefereed preprint (arXiv:2609.22004v1, submitted 18 September 2026) introduces its
Theorem 1.6 with "Our next result disproves Pyber's conjecture and answers on the negative Shalev's
question." and states it as: "For every odd $n\geq 5$, there exists an inverse-closed normal subset
$S\subseteq\operatorname{SL}_{n}(5)=\operatorname{PSL}_{n}(5)$ such that
$|S|\geq|\operatorname{SL}_{n}|/960$, but $\operatorname{diag}(1,-I_{n-1})\notin S^{2}$." (see also
its Theorem 8.2). The Kourovka Notebook answers Problem 20.74(a): "No, there are infinitely many
such groups (O. Sheinfeld, Preprint, 2026, https://arxiv.org/abs/2609.22004)." (arXiv:1401.0300v48).

As of 7 December 2026, the Lean statement `finitelyManySimpleGroupsWithLargeNormalSubset_refuted` is
proved in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom
check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, arXiv:1401.0300v48, Problem 20.74(a) (L. Pyber), https://arxiv.org/abs/1401.0300v48; O. Sheinfeld, On Shalev's Quantitative Version of Thompson's Conjecture, unrefereed preprint, arXiv:2609.22004v1 (2026), Theorems 1.6 and 8.2, https://arxiv.org/abs/2609.22004v1.
