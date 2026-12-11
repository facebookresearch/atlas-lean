# PHP switching lemma and k-evaluations for bounded-depth Frege

Using matching-tree restrictions and $k$-evaluations, every depth-$d$ Frege proof of $\mathrm{PHP}^{n+1}_n$ requires size $\exp(\Omega(n^{6^{-(d+c)}}))$, showing that $S_2(R)$ does not prove the relational pigeonhole principle.

Let $n \ge 1$ and $D = D_0 \cup D_1$ with $|D_0| = n + 1$ pigeons and $|D_1| = n$ holes. Consider partial $1$-$1$ matching restrictions $\rho$ drawn from $\mathcal{Q}_D^p$ (leaving $p n$ unmatched holes and $p n + 1$ unmatched pigeons), and write $\delta(f \upharpoonright \rho)$ for the minimum height of a $1$-$1$ matching decision tree representing $f \upharpoonright \rho$ over the remaining domain $D \upharpoonright \rho$.

**Theorem (Pitassi–Beame–Impagliazzo; Krajíček–Pudlák–Woods).**

1. *Pigeonhole Switching Lemma (Pitassi–Beame–Impagliazzo 1993, Lemma 5):* Let $f$ be an $r$-disjunction over $D = D_0 \cup D_1$ and draw $\rho$ at random from $\mathcal{Q}_D^p$. For $s > 0$, $p \le 1/36$, and $p n \ge 8(s + r)^2$,

    $$
    \Pr_{\rho}\bigl[\delta(f \upharpoonright \rho) \ge s + 1\bigr] < n \alpha^s
    $$

    for every $\alpha > 0$ satisfying $(1 + 36 p^4 n^3 / \alpha^2)^r \le 2$.

2. *Exponential lower bound for depth-$d$ Frege (Pitassi–Beame–Impagliazzo 1993, Theorem 10 and Corollary 11; Krajíček–Pudlák–Woods 1995):* For every fixed depth $d \ge 1$ and all sufficiently large $n$, every depth-$d$ Frege proof of $\mathrm{PHP}^{n+1}_n$ has size at least $\exp(\Omega(n^{6^{-(d+c)}}))$ for a constant $c$ (Theorem 10), and for all sufficiently large $n$, every polynomial-size Frege proof of $\mathrm{PHP}^{n+1}_n$ requires depth $\Omega(\log \log n)$ (Corollary 11).
3. *Independence from $S_2(R)$:* $S_2(R) \nvdash \forall n\, \mathrm{PHP}(R, n)$ (Pitassi–Beame–Impagliazzo 1993, Section 1; Krajíček–Pudlák–Woods 1995, Section 5).

## Depends on

- [Ajtai's superpolynomial lower bound for bounded-depth Frege proofs of PHP](ajtai-bounded-depth-frege-php-superpolynomial.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege](paris-wilkie-translation-theorem.md)

## Sources

- T. Pitassi, P. Beame, and R. Impagliazzo, "Exponential lower bounds for the pigeonhole principle", *Computational Complexity* 3(2):97–140, 1993, [doi:10.1007/BF01200117](https://doi.org/10.1007/BF01200117) (Lemma 5: pigeonhole switching lemma with $p \le 1/36$ and $p n \ge 8(s + r)^2$; Theorem 10: $\exp(\Omega(n^{6^{-(d+c)}}))$ depth-$d$ Frege lower bound; Corollary 11: $\Omega(\log \log n)$ depth bound; Section 1: independence from $S_2(R)$).
- J. Krajíček, P. Pudlák, and A. Woods, "An exponential lower bound to the size of bounded depth Frege proofs of the pigeonhole principle", *Random Structures and Algorithms* 7(1):15–39, 1995, [doi:10.1002/rsa.3240070103](https://doi.org/10.1002/rsa.3240070103) (Sections 3–5: $k$-evaluations, PHP switching lemma, and independence from $S_2(R)$).
