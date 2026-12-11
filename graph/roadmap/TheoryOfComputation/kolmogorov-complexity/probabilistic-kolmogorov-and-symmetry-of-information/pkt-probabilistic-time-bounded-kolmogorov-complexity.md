# Probabilistic time-bounded Kolmogorov complexity pK^t and its conditional form

Fix a time-efficient universal machine $U$ that takes a program $p$, an auxiliary input $y$ and a read-only random string $w$. For $t\in\mathbb{N}$ and strings $x,y$, the **probabilistic $t$-time-bounded Kolmogorov complexity** of $x$ given $y$ is

$$
\mathrm{pK}^t(x\mid y)=\min\Bigl\{k\in\mathbb{N}:\ \Pr_{w\sim\{0,1\}^t}\bigl[\exists p\in\{0,1\}^{\le k}:\ U(p,y,w)\text{ prints }x\text{ within }t\text{ steps}\bigr]\ge\tfrac23\Bigr\},
$$

and $\mathrm{pK}^t(x)=\mathrm{pK}^t(x\mid\varepsilon)$. Thus for a typical public random string $w$ shared by encoder and decoder, $x$ has a $t$-time description of length $k$ relative to $w$; the program may depend on $w$. For a function $t:\mathbb{N}\to\mathbb{N}$ one writes $\mathrm{pK}^{t}(x)$ for $\mathrm{pK}^{t(|x|)}(x)$.

## Remarks

The source's claims beyond the statement above. Hirahara, Ilango, Lu, Nanashima and Oliveira, ECCC TR23-035, Section 2.1: "We say that $K^t_U(x)$ is the $t$-time-bounded Kolmogorov complexity of $x$ (with respect to $U$)." and "It will be useful to consider a randomized variant of $K^t$ where instead of having a deterministic machine that prints $x$, we consider a randomized machine that generates $x$ with high probability." Section 2.1, introducing Equation (6): "For a string $x$, the probabilistic $t$-time-bounded Kolmogorov complexity of $x$ is defined as". Goldberg, Kabanets, Lu and Oliveira, ECCC TR22-072, Section 2.5: "For simplicity, we will assume the encoded machines to $U$ are paddable so that $M$ and $M \circ 0^a$ denote the same machine for every natural number $a$."

## Sources

- Halley Goldberg, Valentine Kabanets, Zhenjian Lu and Igor C. Oliveira, "Probabilistic Kolmogorov Complexity with Applications to Average-Case Complexity", CCC (2022), ECCC TR22-072.
- Shuichi Hirahara, Rahul Ilango, Zhenjian Lu, Mikito Nanashima and Igor C. Oliveira, "A Duality Between One-Way Functions and Average-Case Symmetry of Information", STOC (2023), ECCC TR23-035.
