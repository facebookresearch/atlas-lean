# Almost-sure allocation limit of the two-colour urn

Consider the [randomized play-the-winner urn](randomized-play-the-winner-urn-model.md) with initial masses $u_A,u_B>0$, reinforcement $\beta>0$, and success probabilities $p_A,p_B\in[0,1]$. Assume both failure probabilities $q_A=1-p_A$ and $q_B=1-p_B$ are strictly positive. Let $N_A(n)$ be the number of draws of colour $A$ among the first $n$ draws, and $(U_A(n),U_B(n))$ the masses after the $n$th update. On a single event of probability one, both limits hold:

$$
\lim_{n\to\infty}\frac{N_A(n)}{n}
=\lim_{n\to\infty}\frac{U_A(n)}{U_A(n)+U_B(n)}
=\frac{q_B}{q_A+q_B}.
$$

The common limit is greater than $1/2$ exactly when $p_A>p_B$.

## Depends on

- [Randomized play-the-winner urn model](randomized-play-the-winner-urn-model.md)

## Proof depends on

- [Almost-sure composition limit of the two-colour urn](rpw-almost-sure-composition-limit.md)
- [Centered allocation counts in the two-colour urn](rpw-centered-allocation-counts.md)

## Sources

- L. J. Wei and S. Durham, "The randomized play-the-winner rule in medical trials", *Journal of the American Statistical Association* 73(364) (1978), 840–843 (limiting allocation proportion $q_B / (q_A + q_B)$), <https://doi.org/10.1080/01621459.1978.10480109>.
- Z. D. Bai and F. Hu, [*Asymptotics in randomized urn models*](https://arxiv.org/abs/math/0503521v1), *Annals of Applied Probability* 15 (2005), 914–940, equation (1.1) (both homogeneous-urn limits), the count decomposition before Theorem 2.3, and §5.1 (the displayed two-colour limit vector).
