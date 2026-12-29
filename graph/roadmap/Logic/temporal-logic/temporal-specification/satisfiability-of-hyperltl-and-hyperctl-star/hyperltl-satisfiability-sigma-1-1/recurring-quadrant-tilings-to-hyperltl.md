# Recurring quadrant tilings reduce to HyperLTL satisfiability

Let $(T, \tau_0)$ be a [recurring tiling instance](../recurring-tiling-instance.md): a finite set $T$ of [Wang tiles](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), each tile $\tau$ with north, east, south and west colours $\tau_N, \tau_E, \tau_S, \tau_W$, and a designated tile $\tau_0 \in T$. A *tiling of the quadrant* by $T$ is a map $f : \mathbb N \times \mathbb N \to T$ with $f(i, j)_E = f(i + 1, j)_W$ and $f(i, j)_N = f(i, j + 1)_S$ for all $i, j \in \mathbb N$. The instance is a *yes-instance of the recurring tiling problem* when some tiling $f$ of the quadrant by $T$ has $f(0, j) = \tau_0$ for infinitely many $j \in \mathbb N$.

Take as atomic propositions a proposition $x$ that is not a tile, together with the tiles themselves, so that $AP = \{x\} \cup T$. Write $\mathbf F\psi$ for $\neg\psi\ \mathbf U\ \psi$ and $\mathbf G\psi$ for $\neg\mathbf F\neg\psi$, and read an empty conjunction as true and an empty disjunction as false, for instance as $x_\pi \vee \neg x_\pi$ and $x_\pi \wedge \neg x_\pi$. Let $\varphi_T = \varphi_1 \wedge \cdots \wedge \varphi_7$ for the seven formulas below, each a [HyperLTL](../../hyperltl.md) sentence over $AP$ except $\varphi_2$, which is a conjunction of two such sentences:

1. $\varphi_1 = \forall\pi.\ (\neg x_\pi\ \mathbf U\ (x_\pi \wedge \mathbf X\mathbf G\neg x_\pi))$;
2. $\varphi_2 = (\exists\pi.\ x_\pi) \wedge (\forall\pi_1.\ \exists\pi_2.\ \mathbf F(x_{\pi_1} \wedge \mathbf X x_{\pi_2}))$;
3. $\varphi_3 = \forall\pi_1.\ \forall\pi_2.\ (\mathbf F(x_{\pi_1} \wedge x_{\pi_2}) \to \mathbf G \bigwedge_{\tau \in T} (\tau_{\pi_1} \leftrightarrow \tau_{\pi_2}))$;
4. $\varphi_4 = \forall\pi.\ \mathbf G \bigvee_{\tau \in T} (\tau_\pi \wedge \bigwedge_{\tau' \in T \setminus \{\tau\}} \neg\tau'_\pi)$;
5. $\varphi_5 = \forall\pi.\ \mathbf G \bigvee_{\tau \in T} (\tau_\pi \wedge \bigvee_{\tau' \in T,\ \tau_N = \tau'_S} \mathbf X \tau'_\pi)$;
6. $\varphi_6 = \forall\pi_1.\ \forall\pi_2.\ (\mathbf F(x_{\pi_1} \wedge \mathbf X x_{\pi_2}) \to \mathbf G \bigvee_{\tau \in T} (\tau_{\pi_1} \wedge \bigvee_{\tau' \in T,\ \tau_E = \tau'_W} \tau'_{\pi_2}))$;
7. $\varphi_7 = \exists\pi.\ (x_\pi \wedge \mathbf G\mathbf F\, (\tau_0)_\pi)$.

Then $\varphi_T$ can be effectively constructed from $(T, \tau_0)$, and some set of traces over $AP$ satisfies all seven sentences if and only if $(T, \tau_0)$ is a yes-instance of the recurring tiling problem.

## Remarks

The source's claims beyond the statement above. The conjunction $\varphi_T$ is not itself in prenex form, and moving its quantifiers over the conjunctions turns it into a HyperLTL formula (footnote 3, p. 3:8).

## Depends on

- [HyperLTL](../../hyperltl.md)
- [Recurring tiling instance](../recurring-tiling-instance.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 2.1 (the abbreviations $\mathbf F$ and $\mathbf G$, p. 3:4) and Section 3.2 (Lemma 3.3, its formulas and footnote 3, pp. 3:7–3:8).
