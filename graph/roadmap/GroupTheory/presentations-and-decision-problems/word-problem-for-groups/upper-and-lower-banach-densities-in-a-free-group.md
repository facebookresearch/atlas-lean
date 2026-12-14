# Upper and lower Banach densities of subsets of a free group

Let $X$ be a finite set, $\mathbb{F}_X$ the free group on $X$, $|\omega|$ the length of the reduced word $\omega \in \mathbb{F}_X$, and $B_n = \{\omega \in \mathbb{F}_X : |\omega| \le n\}$ the ball of radius $n$. For $S \subseteq \mathbb{F}_X$, the lower and upper Banach densities of $S$ are

$$\underline{\mu}(S) = \liminf_{n \to \infty} \min_{\omega \in \mathbb{F}_X} \frac{|S \cap \omega B_n|}{|B_n|}, \qquad \overline{\mu}(S) = \limsup_{n \to \infty} \max_{\omega \in \mathbb{F}_X} \frac{|S \cap \omega B_n|}{|B_n|},$$

where $\omega B_n$ is the left translate of $B_n$ by $\omega$. The set $S$ is upper Banach generic (UB-generic) if $\overline{\mu}(S) = 1$, and UB-negligible if its complement is UB-generic, that is, if $\underline{\mu}(S) = 0$. It is lower Banach generic (LB-generic) if $\underline{\mu}(S) = 1$, and LB-negligible if its complement is LB-generic, that is, if $\overline{\mu}(S) = 0$.

## Depends on

- [Free group](../../free-groups/free-group.md)

## Proof depends on

None.

## Sources

- A. Carnevale and M. Cavaleri, "Partial word and equality problems and Banach densities", Advances in Mathematics 368 (2020), article 107133, https://doi.org/10.1016/j.aim.2020.107133; locators follow [arXiv:1811.11134v3](https://arxiv.org/abs/1811.11134v3) (Definition 2.1, and Section 1.1 for the notation $B_n$).
