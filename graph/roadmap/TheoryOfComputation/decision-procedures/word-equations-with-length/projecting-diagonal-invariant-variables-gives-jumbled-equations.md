# Projecting diagonal-invariant variables gives a jumbled equation

Let $E$ be a basic regular word equation $\alpha=\beta$, let

$$
Y=\operatorname{var}(E)\setminus\Delta(E),
$$

and let

$$
E_Y=\bigl(\pi_Y(\alpha)=\pi_Y(\beta)\bigr).
$$

Then $E_Y$ is a jumbled basic regular word equation.

## Depends on

- [Jumbled basic regular equations](jumbled-basic-regular-equations.md)
- [The Nielsen invariant of a basic regular equation](nielsen-invariant-of-basic-regular-equations.md)

## Proof depends on

None.

## Expansion

The proof reduces to Claim 6.3.1: for $x\in\Delta(E)$, deleting $x$ from both sides preserves basic regularity and changes the invariant from $\Upsilon_E$ to $\Upsilon_E\setminus\{(x,x)\}$. The claim splits according to whether $Q_E(\#)=(x,x)$ and uses Definition 5.1 and Remark 5.2. Iterating the claim over all variables of $\Delta(E)$ proves Lemma 6.3. This claim and its two cases need pages before the result is ready to prove.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Lemma 6.3, including Claim 6.3.1.
