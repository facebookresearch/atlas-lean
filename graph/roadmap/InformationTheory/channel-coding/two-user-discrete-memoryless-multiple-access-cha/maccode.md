# Two-user block code

For finite input and output alphabets, positive block length `n`,
and positive message sizes `M₁` and `M₂`, each encoder maps its own message to a word of length
`n` over its input alphabet. The joint decoder maps an output word of length `n` to a pair of
messages. The encoders need not be injective.
See Polyanskiy and Wu, Definition 26.1, pp. 268–269.
