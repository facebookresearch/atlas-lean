# Average error from the decoder's success probabilities

For a code on a channel with
finite input and output alphabets, each output word contributes to correct decoding only for
the pair the decoder returns on that word. Average error is one minus the sum of these pairs'
block probabilities for the corresponding output words, divided by `M₁ * M₂`.
