# Kopparty–Meir–Ron-Zewi–Saraf high-rate locally correctable and testable codes

For every rate below one there are binary linear codes of constant relative distance that are locally correctable, and binary linear codes that are strongly locally testable, with query complexity and running time exp(sqrt(log n * log log n)).

**Theorem (Kopparty–Meir–Ron-Zewi–Saraf, 2017).** For every $r \in (0, 1)$ there exist $\delta > 0$ and explicit infinite families of binary linear codes $\{C_n\}$ of block length $n$, rate at least $r$ and relative distance at least $\delta$, such that:

1. (Local correction) there is such a family that is locally correctable from a $\delta/2$ fraction of errors: a randomized algorithm, given $i \in [n]$ and oracle access to any $z$ within relative distance $\delta/2$ of a codeword $c$, outputs $c_i$ with probability at least $2/3$, with query complexity and running time at most $\exp\bigl(\sqrt{\log n \cdot \log\log n}\bigr)$;
2. (Local testing) there is such a family that is strongly locally testable with query complexity and running time at most $\exp\bigl(\sqrt{\log n \cdot \log\log n}\bigr)$: a randomized algorithm with oracle access to any $z \in \{0,1\}^n$ makes that many non-adaptive queries, accepts every codeword with probability $1$, and rejects every $z \notin C_n$ with probability at least $\operatorname{dist}(z, C_n)$, the relative Hamming distance to the code.

The two families may have different distance constants; each is a separate construction.

## Expansion

Start from codes over large alphabets with rate close to $1$ and sub-constant relative distance that are locally correctable or testable with few queries, and apply the Alon–Luby distance-amplification method with sampler graphs: it raises the relative distance to a constant while multiplying the query complexity only by a factor polynomial in the inverse of the target distance and the rate loss. The authors show that local correctors and local testers survive the transformation, which gives large-alphabet codes approaching the Singleton bound with sub-polynomial query complexity; concatenation with good binary codes then yields the binary statements.

Key unstated prerequisites needed before this node is ready for formalization:

- Local correction and strong local testing as in the cited definitions (success probability $2/3$; perfect completeness and rejection probability at least the distance).
- The Alon–Luby distance-amplification transformation with sampler graphs, and its effect on local correctors and testers.
- Concatenation with binary codes preserving local correctability and testability.

## Depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Locally testable code](../ltc.md)

## Proof depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Locally testable code](../ltc.md)
- [Kopparty–Saraf–Yekhanin high-rate locally decodable multiplicity codes](kopparty-saraf-yekhanin-multiplicity-codes.md)
- [Expander code distance](../../expander-code-distance.md)

## Sources

- S. Kopparty, O. Meir, N. Ron-Zewi and S. Saraf, "High-rate locally correctable and locally testable codes with sub-polynomial query complexity", *Journal of the ACM* 64(2) (2017), Article 11, [doi:10.1145/3051093](https://doi.org/10.1145/3051093) (Theorems 1.1 and 1.2, with Definitions 2.3 and 2.5 of local correction and strong local testing).
