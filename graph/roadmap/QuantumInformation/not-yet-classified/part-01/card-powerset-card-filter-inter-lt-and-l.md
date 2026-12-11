# Random-sampling error bound for the full BB84 test event

**Random-sampling error bound for the full BB84 test event**, the bound that Axiomatic AI's formalization attributes to Nielsen & Chuang, Exercise 12.27. The bits form a set $S$ of $2n$ elements, $E \subseteq S$ is the set of bits in error, and the check bits $C$ form a uniformly random $n$-element subset of $S$. For all natural numbers $s \ge 1$ and $t$ and every real $\varepsilon \ge 0$ with $s + \varepsilon n \le t$, the probability $p$ of the full test event, *fewer than $s$ errors on the check bits $C$* **and** *more than $t$ errors on the untested rest $S \setminus C$*, that is, the number of $n$-element subsets $C \subseteq S$ with $\lvert C \cap E\rvert \lt s$ and $\lvert E \setminus C\rvert \gt t$ divided by $\binom{2n}{n}$, satisfies

$$p \le (2n + 1)\, 2^{-\varepsilon^2 n / 4}.$$

Here $\lvert E \setminus C\rvert$ counts the errors on the untested bits $S \setminus C$, as $E \subseteq S$.

## Remarks

Axiomatic AI's formalization states the bound under the hypothesis $\varepsilon n \le \lvert E\rvert - 2(s-1)$ instead of $s + \varepsilon n \le t$; with $t = s + \varepsilon n$ and $\lvert E\rvert = t + 1$ that hypothesis forces $s \le 3$.

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University Press, 2000, Exercise 12.27, the exercise that Axiomatic AI's formalization cites. That formalization states the bound, with the hypothesis $\varepsilon n \le \lvert E\rvert - 2(s-1)$ and without proof, as `Finset.card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow` in `AxQM/ToMathlib/InformationTheory/RandomSamplingErrorBound.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167).
