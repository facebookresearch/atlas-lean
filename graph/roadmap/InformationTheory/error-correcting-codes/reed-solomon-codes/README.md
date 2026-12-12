# Reed–Solomon codes

## The code

- [Reed-Solomon encoder](encode.md)
- [Reed-Solomon encoder as a linear map](encode-lin.md)
- [Reed-Solomon code](code.md)
- [Root count at distinct points](card-eval-eq-zero-le.md)
- [Nonzero Reed-Solomon codewords are heavy](le-hamming-norm-encode.md)
- [The Reed-Solomon encoder is injective on low-degree polynomials](inj-on-encode.md)
- [Dimension of a Reed-Solomon code](finrank-code.md)
- [Lower bound on the minimum distance of a Reed-Solomon code](le-min-dist-code.md)
- [A low-weight Reed-Solomon codeword](exists-codeword-hamming-norm-le.md)
- [Reed-Solomon codes are MDS](min-dist-code.md)
- [Reed-Solomon codes meet the Singleton bound](min-dist-code-eq-singleton.md)

## Berlekamp-Welch decoding

- [Berlekamp-Welch key equations](is-key-solution.md)
- [The key equations are solvable](exists-is-key-solution.md)
- [Every solution of the key equations reveals the message](eq-mul-of-is-key-solution.md)
- [The quotient of a key-equation solution is the message](div-by-monic-eq-of-is-key-solution.md)
- [Solver for the key equations](key-solver.md)
- [A key-equation solver by choice](of-choice.md)
- [Berlekamp-Welch decoder](decode.md)
- [What the decoder returns](decode-eq-some-iff.md)
- [The decoder fails exactly when no codeword is close](decode-eq-none-iff.md)
- [Berlekamp-Welch corrects every error of weight at most $\lfloor (n-k)/2 \rfloor$](decode-encode-add.md)

## Interpolation for list decoding

- [Bivariate interpolation: closed-form degree choices](bivariate-interpolation-closed-form-degree-choic/README.md)
- [Goppa algebraic-geometry codes and their parameters](goppa-algebraic-geometry-codes.md)
- [Gabidulin maximum rank distance codes](gabidulin-mrd-codes.md)

## Related topics

- [List decoding](../list-decoding/README.md): beyond half the minimum distance, Reed–Solomon codes of rate $R$ are list decodable up to a $1 - \sqrt{R}$ fraction of errors (Johnson bound), and the Guruswami–Sudan algorithm is proved correct for any admissible parameters.
- [Bounds on code size](../bounds-on-code-size/README.md): the Singleton bound that Reed–Solomon codes meet with equality.
