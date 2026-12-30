# Fatou-closedness of the cone of dominated claims under NFLVR

Let $S$ be a càdlàg $\mathbb R^d$-valued semimartingale on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{0\le t\le T},\mathbb P)$ satisfying the usual conditions, with finite horizon $T$. For a predictable $S$-integrable portfolio $H$, write $G=H\cdot S$ for the vector stochastic integral starting at zero. The portfolio is admissible if there is a deterministic constant $a\ge 0$, depending on $H$, with $G_t\ge -a$ almost surely for all $0\le t\le T$.

Let $K$ be the set of terminal gains $G_T$ of admissible portfolios, and let $C_0=K-L^0_+$ be the set of random variables $g-h$ with $g\in K$ and $h\ge 0$ almost surely, all random variables being taken over $(\Omega,\mathcal F_T,\mathbb P)$. Thus $C_0$ consists of the claims dominated by an admissible terminal gain. Let $C=C_0\cap L^\infty$. Suppose that the market satisfies no free lunch with vanishing risk, meaning $\overline C^{\,\lVert\cdot\rVert_\infty}\cap L^\infty_+=\{0\}$, where the closure is taken in the norm of $L^\infty$.

Then $C_0$ is Fatou-closed: if $(f_n)_{n\ge 1}$ is a sequence in $C_0$, there is a deterministic constant $c\ge 0$ with $f_n\ge -c$ almost surely for every $n$, and $f_n\to f$ almost surely for a real-valued random variable $f$, then $f\in C_0$.

## Depends on

- [Semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md)
- [Stochastic integral against a semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md)

## Proof depends on

The proof prerequisites still to be stated are listed under Expansion.

## Expansion

State on separate pages, with Kabanov's locators, the steps of the proof of Theorem 3.1 in Kabanov (1997):

- the equivalence of NFLVR with no arbitrage together with boundedness in probability of the terminal gains of the portfolios with $G\ge -1$ (Lemma 2.2; proof prerequisite);
- the extraction of almost surely convergent forward convex combinations from a sequence of nonnegative random variables (Appendix, Lemma A; proof prerequisite);
- the closedness of the set of gain processes $H\cdot S\ge -1$ in the semimartingale (Émery) topology, credited there to Mémin, together with the convexity and pasting properties that Section 1 requires of that set and the stopping and switching rules of Lemma 2.3 (Section 1, the example after Theorem 1.2; proof prerequisite);
- the existence of a maximal element in a nonempty closed subset of $L^0$ that is bounded in probability, and the uniform convergence in probability of a sequence of gain processes whose terminal values converge to such a maximal element (Section 3, before the proof of Theorem 3.1, and Lemma 3.2; proof prerequisite);
- the convergence in the semimartingale topology of forward convex combinations of the martingale and finite-variation parts (Lemmas 2.5 to 2.8 and Lemma 3.3; proof prerequisite).
- Check the statement against Theorem 3.1 of Kabanov (1997), in the setting of Section 1 and the example after Theorem 1.2.

## Sources

- Yu. M. Kabanov, “On the FTAP of Kreps–Delbaen–Schachermayer,” in *Statistics and Control of Stochastic Processes* (Moscow, 1995/1996), World Scientific, 1997, 191–203: Theorem 3.1 (the Fatou-closedness of $C_0$ under NFLVR) in the setting of Section 1, applied to the set of stochastic integrals $H\cdot S\ge -1$ as in the example after Theorem 1.2 and in Theorem 1 of the Addendum. Author's copy: https://ykabanov.perso.math.cnrs.fr/pdf/61%28WSDISTR%29.pdf
