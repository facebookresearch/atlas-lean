# Mixed Post correspondence on Claus instances

Let $\Sigma=\{s_1,\ldots,s_n\}$, with $n\ge 9$. Bell and Hirvensalo's Claus restriction
prescribes the form of the minimal mixed solution words:

$$
s_1 v s_n,\qquad v\in(\Sigma\setminus\{s_1,s_n\})^*.
$$

For the mixed problem, the proof of Halava, Harju and Hirvensalo's Theorem 13 chooses a
solution $w$ of **minimum length**: no nonempty mixed solution of the same pair $(h,g)$ has
fewer letters than $w$. This differs from the meaning of *minimal* for ordinary PCP solutions
in their §2: not a concatenation of shorter ordinary solutions.

Bell and Hirvensalo's Theorem 2 states that even for Claus instances, there is no algorithm
deciding whether two given morphisms from $\Sigma^*$ to binary words admit a mixed solution.

## Depends on

- [The mixed modification of Post's correspondence problem](mixed-post-correspondence.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for Claus instances of size 7](../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)

## Expansion

Separate the ordinary-to-mixed correspondence for the constructed Claus instances from the
alphabet-size bound. Theorem 13 of Halava, Harju and Hirvensalo treats a mixed solution of minimal
length for their seven-letter construction; Theorem 2 of Bell and Hirvensalo is the statement
for $n\ge 9$. Record the reduction with the promised form of the minimal solutions and the
specified number of letters.

## Sources

- P. C. Bell and M. Hirvensalo, [“On injectivity of quantum finite automata”](https://doi.org/10.1016/j.jcss.2021.05.002), *J. Comput. System Sci.* 122 (2021), 19–33. [Author version](https://arxiv.org/abs/1907.01471v2), §3.1, Definition 2 and Theorem 2.
- V. Halava, T. Harju and M. Hirvensalo, [“Undecidability bounds for integer matrices using Claus instances”](https://doi.org/10.1142/S0129054107005066), *Int. J. Found. Comput. Sci.* 18 (2007), 931–948. [Authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf), §2, construction (2.1) and Theorem 5; §6, Problem 11 and Theorem 13.
