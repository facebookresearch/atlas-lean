# Kleene star max-times path-weight representation of max-linear SCMs

Every recursive max-linear structural causal model on a DAG admits the unique closed-form solution $X = B \odot Z$, where the max-linear coefficient matrix $B = C_0^* \odot D$ is given by the max-times Kleene star and entry $b_{ij}$ equals the maximum path weight from $j$ to $i$.

Let $X$ follow a recursive max-linear SCM on a finite DAG $G = (V, E)$ ($|V| = d \ge 1$) with off-diagonal edge-weight matrix $C_0 \in [0, \infty)^{d \times d}$ ($(C_0)_{ii} = 0$, $(C_0)_{ij} = c_{ij} > 0$ for $(j \to i) \in E$, $0$ otherwise), innovation-scale diagonal matrix $D = \operatorname{diag}(c_{11}, \dots, c_{dd})$ with $c_{ii} > 0$, and positive innovations $Z = (Z_1, \dots, Z_d)^\top$.

Equip $[0, \infty)^{d \times d}$ with the **max-times matrix operations** $(A \vee B)_{ij} = \max(A_{ij}, B_{ij})$ and $(A \odot B)_{ij} = \max_{1 \le k \le d} A_{ik} B_{kj}$, with identity matrix $I_d$ and powers $C_0^{\odot 0} = I_d$, $C_0^{\odot (k+1)} = C_0^{\odot k} \odot C_0$. Because $G$ is acyclic, every directed path has length at most $d - 1$, so $C_0^{\odot d} = 0$, and the **Kleene star matrix**

$$
C_0^* = \bigvee_{k=0}^{d-1} C_0^{\odot k}
$$

is finite and satisfies $C_0^* = I_d \vee (C_0 \odot C_0^*)$.

Then the unique solution of the recursive max-linear equations $X = C_0 \odot X \vee D \odot Z$ is

$$
X_i = \bigvee_{j=1}^d b_{ij} Z_j \qquad (i \in V), \qquad B = (b_{ij}) = C_0^* \odot D,
$$

where for each pair $(i, j) \in V \times V$ the **max-linear coefficient** $b_{ij}$ is

$$
b_{ij} = \begin{cases} c_{ii} & \text{if } i = j, \\ c_{jj}\, \max\limits_{p \in P_{j \to i}} \prod_{(u \to v) \in p} c_{vu} & \text{if } j \in \mathrm{an}_G(i), \\ 0 & \text{otherwise,} \end{cases}
$$

with $P_{j \to i}$ denoting the finite set of all directed paths in $G$ from $j$ to $i$. A path attaining the maximum is called a **max-weighted** (or **critical**) path from $j$ to $i$.

## Depends on

- [Recursive max-linear structural causal model](max-linear-structural-causal-model.md)

## Proof depends on

- [Recursive max-linear structural causal model](max-linear-structural-causal-model.md)

## Sources

- N. Gissibl and C. Klüppelberg, *Max-linear models on directed acyclic graphs*, Bernoulli 24 (2018), 2693–2720, [DOI:10.3150/17-BEJ941](https://doi.org/10.3150/17-BEJ941), Section 2, Theorem 2.2 and Theorem 2.4.
- C. Améndola, C. Klüppelberg, S. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Section 2.2 (Eqs. 2.3–2.5).
