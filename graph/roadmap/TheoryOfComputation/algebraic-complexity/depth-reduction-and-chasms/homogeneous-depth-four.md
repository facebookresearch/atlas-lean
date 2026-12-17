# Homogeneous depth-four circuits with bounded bottom fan-in

Let $\mathbb{F}$ be a field. A **$\Sigma\Pi^{[a]}\Sigma\Pi^{[t]}$ circuit** of top fan-in $s$ computes a polynomial of the form

$$
C(x) = \sum_{i=1}^{s} \prod_{j=1}^{a_i} Q_{i,j}(x), \qquad a_i \le a,\ \deg Q_{i,j} \le t,
$$

where each $Q_{i,j}$ is given as a sum of monomials. Its **top fan-in** is the number $s$ of summands. Its **size** is the number of its gates: the output addition gate, one multiplication gate for each summand, one addition gate for each $Q_{i,j}$, and one multiplication gate for each monomial listed in $Q_{i,j}$. The circuit is **homogeneous** if every $Q_{i,j}$ is homogeneous and every product $\prod_j Q_{i,j}$ has the same degree $d$. A **$\Sigma\Pi\Sigma$ circuit** (depth three) is the case $t = 1$, i.e. a sum of products of affine linear forms; its top fan-in is again the number $s$ of products, and its **formal degree** is $\max_i a_i$.

## Remarks

Top fan-in and size are different parameters. Each summand has its own multiplication gate, so the top fan-in is at most the size, and so is the number of distinct monomials computed in the layer nearest the inputs; a monomial listed twice counts twice, and a single variable, as such a circuit, has top fan-in $1$ and size $4$.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Sources

- M. Agrawal, V. Vinay, "Arithmetic circuits: a chasm at depth four", FOCS (2008).
- A. Gupta, P. Kamath, N. Kayal, R. Saptharishi, "Approaching the chasm at depth four", Journal of the ACM 61 (2014); CCC (2013); ECCC TR12-098, revision 3, §1, "The model", equation (1), and "Background" (size as the number of operations).
- R. Saptharishi, "A survey of lower bounds in arithmetic circuit complexity", version 9.0.3 (2021), Chapter 19, Definition 19.1, <https://github.com/dasarpmar/lowerbounds-survey/releases/tag/v9.0.3>.
