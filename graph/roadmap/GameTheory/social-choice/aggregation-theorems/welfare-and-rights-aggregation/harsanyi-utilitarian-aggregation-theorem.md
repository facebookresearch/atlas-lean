# Harsanyi's utilitarian aggregation theorem

Let $C$ be a finite set of outcomes and let $L=\Delta(C)$ be the set of lotteries on $C$, a convex set under mixtures $\alpha p+(1-\alpha)q$ with $\alpha\in[0,1]$. Let $n\ge 1$, and let $\succsim_0$ (the social preference) and $\succsim_1,\dots,\succsim_n$ (the individual preferences) be preference relations on $L$ that each satisfy the von Neumann–Morgenstern axioms. For $i=0,1,\dots,n$ let $u_i\colon C\to\mathbb{R}$ be such that the expected utility

$$U_i(p)=\sum_{c\in C}p(c)\,u_i(c)$$

represents $\succsim_i$. Suppose the social preference satisfies *Pareto indifference*: if $p\sim_i q$ for every $i\in\{1,\dots,n\}$, then $p\sim_0 q$. Then there are real numbers $a_1,\dots,a_n$ and $b$ such that

$$U_0(p)=\sum_{i=1}^{n}a_i\,U_i(p)+b\qquad\text{for all }p\in L.$$

Moreover:

1. If $p\succsim_i q$ for every $i\in\{1,\dots,n\}$ implies $p\succsim_0 q$ (semistrong Pareto), then the numbers can be chosen with $a_i\ge 0$ for all $i$.
2. If in addition $p\succsim_i q$ for every $i\in\{1,\dots,n\}$ together with $p\succ_j q$ for some $j\in\{1,\dots,n\}$ implies $p\succ_0 q$ (strong Pareto), then the numbers can be chosen with $a_i>0$ for all $i$.

## Remarks

The source's claims beyond the statement above. Harsanyi (1955) assumes von Neumann–Morgenstern-type postulates for social and individual preferences (Postulates a and b, p. 312) and Pareto indifference (Postulate c, p. 312). He normalizes the social welfare function $W$ to vanish when every individual utility vanishes (p. 313) and concludes that $W=\sum_i a_iU_i$ (Theorem V, p. 314); this is the representation above with $b=0$. In footnote 12 (p. 314) he notes that a further postulate is needed to exclude negative weights. Fishburn (1984) (not read; unverified) and Border (1985) (not read; unverified) give proofs of the representation, Border's by a separating hyperplane argument. Blackorby, Donaldson and Weymark (1999, Section 1, first paragraph) summarize the theorem in this form: Pareto indifference yields an affine representation, the weights can be taken nonnegative under their Weak Preference Pareto condition (the semistrong Pareto condition of part 1), and they can be taken positive under Strong Pareto. The same paragraph warns that these are statements about one suitable choice of weights: none of the three Pareto conditions makes the affine representation unique, and the stronger conditions do not force the weights of every affine representation to be nonnegative or positive. Uniqueness follows from an additional preference diversity condition, equivalent to linear independence of the individual utility functions together with the constant function $1$. Weymark (1991, Theorem 8) (not read; unverified) and d'Aspremont and Mongin (2008, Section 7.1) (not read; unverified) are further references for parts 1 and 2.

## Expansion

1. Represent each preference by its expected utility function $U_i$, which is affine on $L$, using the von Neumann–Morgenstern representation theorem.
2. Define the affine map $T\colon L\to\mathbb{R}^n$ by $T(p)=(U_1(p),\dots,U_n(p))$. Pareto indifference says that $T(p)=T(q)$ implies $U_0(p)=U_0(q)$, so $U_0=g\circ T$ for a function $g$ on the convex set $T(L)$.
3. Show that $g$ is affine on $T(L)$: convex combinations of points of $T(L)$ are images of the corresponding mixtures in $L$, and $U_0$ is affine. Extend $g$ to an affine function $v\mapsto\sum_i a_i v_i+b$ on $\mathbb{R}^n$; this gives the representation.
4. For nonnegative weights, apply a theorem of the alternative (such as Motzkin's transposition theorem) to the difference vectors $T(p)-T(q)$: if no representing weight vector were nonnegative, there would be lotteries $p,q$ with $U_i(p)\ge U_i(q)$ for every $i\ge 1$ and $U_0(p)<U_0(q)$, contradicting the hypothesis of part 1 (semistrong Pareto).
5. For strictly positive weights under strong Pareto, apply Stiemke's lemma to the same difference vectors in the same way.

## Depends on

- [Existence of an expected-utility representation](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio.md)
- [Expected utility of a lottery](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md)
- [Probability mixture of two lotteries](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/mix.md)

## Sources

- [John C. Harsanyi, *Cardinal Welfare, Individualistic Ethics, and Interpersonal Comparisons of Utility*, *Journal of Political Economy* 63(4):309–321, 1955](https://doi.org/10.1086/257678): Postulates a, b and c (p. 312), the zero normalization and Theorems I–IV (pp. 313–314), Theorem V and footnote 12 (p. 314).
- Peter C. Fishburn, *On Harsanyi's utilitarian cardinal welfare theorem*, *Theory and Decision* 17(1):21–28, 1984, [doi:10.1007/BF00140053](https://doi.org/10.1007/BF00140053) (not read; unverified).
- Kim C. Border, *More on Harsanyi's utilitarian cardinal welfare theorem*, *Social Choice and Welfare* 1(4):279–281, 1985, [doi:10.1007/bf00649263](https://doi.org/10.1007/bf00649263), proof of the affine representation by a separating hyperplane argument (not read; unverified).
- Charles Blackorby, David Donaldson and John A. Weymark, *Harsanyi's social aggregation theorem for state-contingent alternatives*, *Journal of Mathematical Economics* 32(3):365–387, 1999, [doi:10.1016/S0304-4068(98)00051-2](https://doi.org/10.1016/S0304-4068(98)00051-2), Section 1 (introduction), first paragraph, for parts 1 and 2 and for the distinction between some choice of weights and every representation.
- John A. Weymark, *A reconsideration of the Harsanyi–Sen debate on utilitarianism*, in J. Elster and J. E. Roemer (eds.), *Interpersonal Comparisons of Well-Being*, Cambridge University Press, 1991, Chapter 8, pp. 255–320, Theorem 8, parts (b) and (c), for parts 1 and 2 (not read; unverified).
- Claude d'Aspremont and Philippe Mongin, *A welfarist version of Harsanyi's aggregation theorem*, in M. Fleurbaey, M. Salles and J. A. Weymark (eds.), *Justice, Political Liberalism, and Utilitarianism: Themes from Harsanyi and Rawls*, Cambridge University Press, 2008, Chapter 7, Section 7.1, pp. 184–185 (chapter pp. 184–197), for positive weights under strong Pareto (not read; unverified).
