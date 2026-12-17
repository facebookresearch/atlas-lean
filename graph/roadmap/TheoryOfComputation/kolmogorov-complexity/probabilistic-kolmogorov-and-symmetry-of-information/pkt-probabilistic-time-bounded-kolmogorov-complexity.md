# Probabilistic time-bounded Kolmogorov complexity pK^t and its conditional form

Fix a time-efficient universal machine $U$ that takes a program $p$, an auxiliary input $y$ and a read-only random string $w$. For $t\in\mathbb{N}$ and strings $x,y$, the **probabilistic $t$-time-bounded Kolmogorov complexity** of $x$ given $y$ is

$$
\mathrm{pK}^t(x\mid y)=\min\Bigl\{k\in\mathbb{N}:\ \Pr_{w\sim\{0,1\}^t}\bigl[\exists p\in\{0,1\}^{\le k}:\ U(p,y,w)\text{ prints }x\text{ within }t\text{ steps}\bigr]\ge\tfrac23\Bigr\},
$$

and $\mathrm{pK}^t(x)=\mathrm{pK}^t(x\mid\varepsilon)$. Thus for a typical public random string $w$ shared by encoder and decoder, $x$ has a $t$-time description of length $k$ relative to $w$; the program may depend on $w$. For a function $t:\mathbb{N}\to\mathbb{N}$ one writes $\mathrm{pK}^{t}(x)$ for $\mathrm{pK}^{t(|x|)}(x)$.

## Remarks

The source's claims beyond the statement above. Hirahara, Ilango, Lu, Nanashima and Oliveira, ECCC TR23-035, Section 2.1, name $K^t_U(x)$ the time-bounded Kolmogorov complexity of $x$ (time bound $t$, relative to $U$), and introduce a randomized counterpart of $K^t$: a randomized machine that outputs $x$ with high probability takes the place of the deterministic machine printing $x$. Their Equation (6), in the same section, defines the probabilistic, $t$-time-bounded version for any string $x$. Goldberg, Kabanets, Lu and Oliveira, ECCC TR22-072, Section 2.5, simplify by taking the machines encoded for $U$ to be paddable: $M$ and $M \circ 0^a$ denote one and the same machine, whatever the natural number $a$.

## Sources

- Halley Goldberg, Valentine Kabanets, Zhenjian Lu and Igor C. Oliveira, "Probabilistic Kolmogorov Complexity with Applications to Average-Case Complexity", CCC (2022), ECCC TR22-072.
- Shuichi Hirahara, Rahul Ilango, Zhenjian Lu, Mikito Nanashima and Igor C. Oliveira, "A Duality Between One-Way Functions and Average-Case Symmetry of Information", STOC (2023), ECCC TR23-035.
