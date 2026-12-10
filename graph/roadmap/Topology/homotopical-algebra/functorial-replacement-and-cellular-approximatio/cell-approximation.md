# Cell Approximation

For cofibrant generation data `d`, a functor `Arrow C ⥤ Arrow C` sending
`f : X ⟶ Y` to the first factor `Q X ⟶ Z` of the `d.I` factorization of
`Q.map f`, where `Q = (CofibrantReplacementData.fromGeneration d).Q`.

## Sources

- adapted from P. S. Hirschhorn, *Model Categories and Their Localizations* (American Mathematical Society, 2003), Proposition 8.1.23(1). Here `Q.map f` is factored, then the second factor is composed with the replacement counit at `Y`.
