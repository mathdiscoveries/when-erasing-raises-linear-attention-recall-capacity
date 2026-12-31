# When erasing raises linear-attention recall capacity

Lean 4 proofs of the results of the companion paper by Tyler B. Hughes, at
https://mathdiscoveries.org/results/when-erasing-raises-linear-attention-recall-capacity.

A memory stores an ordered sample of independent uniform spherical keys of
dimension d and values of dimension r. At each step a measurable function
of the history through the current pair chooses a real write strength and
an erase rate in [0,1]. Write-only schedules fix the latter at zero. Recall
requires the matching value to score strictly above every rival at every
key after the last update. A tie counts as failure.

The capacity counts the largest initial interval of loads from two onward
for which each load admits a schedule with recall probability at least
one half. The asymptotic statements concern d tending to infinity with
d^ε ≤ r ≤ d^(1/ε) for fixed 0 < ε < 1.

## Proof status

The Lean library proves all seven declarations listed in
`comparator.json`. For r,d ≥ 2, `scale_comparisons` orders the three
threshold expressions and identifies the ranges of equality and strict
improvement. The theorem `gain_curve` proves strict increase of
(3x+2)/(2x+3) on [1,2] and the endpoint value 8/7.

For integer loads from two through rd/(10 log(rd)) in the regime above,
`small_load_uniform` proves that the infimum of success probabilities
tends to one with unit writes and zero erasure.

For any fixed δ > 0, `upper_limit` proves that the supremum of success
probabilities over all integer loads at least two and at least (1+δ)
times the upper threshold tends to zero in this regime. The threshold
is M_write for write-only schedules and M_up for general schedules.

For every fixed δ in (0,1), `achieving_schedules` gives a family of
schedules whose success probabilities tend uniformly to one for loads
from two through (1−δ) times M_write in write-only mode or M_low with
erasure. Here M_write = rd/(2 log(rd) + log r), and M_up replaces
log r by log min(r,d). M_low agrees with M_up through r = d² and
uses log(r/d) above that boundary.

In this regime, `capacity_bounds` gives write-only capacity asymptotic
to M_write and bounds general capacity between (1−δ) M_low and
(1+δ) M_up eventually for each δ > 0. If log r / log d tends to
ρ in (0,∞), `strict_gain` gives an eventual fixed multiplicative gain
above one exactly when ρ > 1. The capacity ratio tends to one for
ρ ≤ 1 and to (3ρ+2)/(2ρ+3) for 1 < ρ ≤ 2. For ρ > 2,
`causal_linear_attention_erasure_dichotomy` bounds every real cluster
point between (3ρ+2)/(3ρ+1) and (3ρ+2)/(2ρ+3).

## Files and build

Use Lean and Mathlib v4.35.0. Run `lake build CausalEraseGatesRaiseLinearAttentionRecall.Verify Solution`
to compile the library, its sanity tests and the axiom queries.
`Challenge.lean` specifies the intended results with placeholder proofs.
`Solution.lean` imports the proved library.

In `CausalEraseGatesRaiseLinearAttentionRecall/`, start with
`Definitions.lean` for the model and `Main.lean` for the imports.
`Thresholds.lean` assembles the results from `LoadLimit.lean` and
`Converse.lean` and the capacity and separation arguments.
The mathematical statements, written argument and proof correspondence
are in `sources/target.md`, `sources/proof.md` and `sources/lean-proof.md`.

## Prior Work and Antecedents

- **Joel A. Tropp**, *"Freedman's inequality for matrix martingales"* (`https://doi.org/10.1214/ECP.v16-1624`) — Also arXiv:1101.3039, read in full. The written proof uses Corollary 1.3, the inequality for rectangular matrices, for the martingale estimates behind achieving_schedules and causal_linear_attention_erasure_dichotomy. The Lean proof does not use it. Lean uses a direct vector argument in vector_concentration. For independent summands the operator estimate in raw_concentration uses a separate trace exponential argument.
- **Imanol Schlag, Kazuki Irie, and Jürgen Schmidhuber**, *"Linear Transformers Are Secretly Fast Weight Programmers"* (`arXiv:2102.11174`) — Read in full. Linear attention as a matrix memory of outer products.
- **Songlin Yang, Bailin Wang, Yu Zhang, Yikang Shen, and Yoon Kim**, *"Parallelizing Linear Transformers with the Delta Rule over Sequence Length"* (`arXiv:2406.06484`) — Read in full. The delta-rule update, with one strength for erasing and writing.
- **Mu Qiao**, *"Attention as Conditioning: What Classical Learning Theory Predicts About Linear Transformers"* (`arXiv:2508.08289`) — Read in full. Theorem 2 gives identification of order d^2/log d uniform spherical pairs by a sum of outer products at equal widths, as a case of a sufficient condition for any two widths with an unspecified constant. small_load_uniform changes this achievability result to an explicit load: for fixed ε in (0,1), d tending to infinity and d^ε ≤ r ≤ d^(1/ε), the infimum of the recall probabilities with unit writes and zero erasure over integer loads from two through rd/(10 log(rd)) tends to one. The Lean proof is its own, with an exponential moment bound for each ordered pair where the paper uses Bernstein's inequality.
- **Juno Kim, Eshaan Nichani, Denny Wu, Alberto Bietti, and Jason D. Lee**, *"Sharp Capacity Scaling of Spectral Optimizers in Learning Associative Memory"* (`arXiv:2603.26554`) — Abstract only. Capacity of a linear associative memory trained by one step of Muon, SGD or Newton's method. Not cited in the paper, since it concerns training and has no causal gates.
- **Pingwei Sun, Yuxuan Hu, Jianchao Tan, Xue Wang, Jiaqi Zhang, Yifan Lu, Yerui Sun, Yuchen Xie, Xunliang Cai**, *"FG$^2$-GDN: Enhancing Long-Context Gated Delta Networks with Doubly Fine-Grained Control"* (`arXiv:2604.19021`) — Abstract only. A gated delta network with channel-wise strengths and separate control of erasing and writing. Not cited in the paper. The abstract states no capacity theorem.
- **Nicholas Barnfield, Juno Kim, Eshaan Nichani, Jason D. Lee, and Yue M. Lu**, *"Sharp Capacity Thresholds in Linear Associative Memory: From Top-1 Retrieval to Tail-Average Learning"* (`arXiv:2605.05189`) — Read in full. Sharp threshold d^2/(n log n) = 2 for square matrices computed from all Gaussian pairs, constant 8 for the correlation matrix memory, and adaptive sparse repair.
- **Alessio Giorlandino, Sebastian Goldt, and Antoine Maillard**, *"Factual recall in linear associative memories: sharp asymptotics and mechanistic insights"* (`arXiv:2605.10795`) — Read in full. The constant 1/2 for n log n/d^2 in a decoupled version of the square problem. Section 5.2 of version 2 derives it by statistical physics as Result 1. Theorem 1 proves the capacity threshold of the decoupled problem rigorously, and Corollary 1 states the value 1/2 at full rank for the decoupled and the original problem. See row C2 of `sources/litsearch.md`.
- **Ali Hatamizadeh, Yejin Choi, and Jan Kautz**, *"Gated DeltaNet-2: Decoupling Erase and Write in Linear Attention"* (`arXiv:2605.22791`) — Read in full. Separate channel-wise erase and write gates with values in [0,1], and a decay.
- **Sayak Dutta**, *"CARVE: Content-Aware Recurrent with Value Efficiency for Chunk-Parallel Linear Attention"* (`arXiv:2606.27229`) — Abstract only. A recurrent memory whose erase and write gates also read the stored state. Not cited in the paper, since the abstract states no capacity threshold for random pairs.
- **Ayoub Ghriss and Sourav Chakraborty**, *"Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones"* (`arXiv:2607.17419`) — Abstract only. Kernel feature maps and recall as a spherical packing problem. Not cited in the paper, since it concerns feature maps and not gates.
- **Jianhai Zhang, Donghao Zhang, Pattarawut Charatpangoon, Bijoy Menon, M. Ethan MacDonald, Wu Qiu, Aravind Ganesh**, *"A Geometry-Based Capacity Theory for Finite-Feature Associative Memory"* (`arXiv:2610.09056`) — Abstract only. Retrieval quality of a Hebbian memory with finitely many features. Not cited in the paper, since it has no erase gates and another measure of recall.
- **Johan Lindqvist and Antonio Orvieto**, *"Eliciting the Recall Capacity of Linear Attention"* (`arXiv:2611.32969`) — Abstract only. Measured recall of trained linear-attention models.
- **Sanghyeok Chu, Pyunghwan Ahn, Gwangmo Song, Seung Hwan Kim, Honglak Lee, Bohyung Han**, *"Interference-Aware DeltaNet for Streaming Data"* (`arXiv:2611.34985`) — Abstract only. A delta rule that chooses its write direction to reduce interference with past keys. Not cited in the paper. The abstract states no capacity theorem.
- **HanGyeol Lee, Ananda Phan Iman, and Chang Wook Ahn**, *"Above the Critical Load: Maximizing Factual Recall in a Saturated Linear Associative Memory"* (`arXiv:2612.00075`) — Read in full. Largest recalled fraction above the perfect-recall threshold.
- **Hao Guo, Sudhaunshu Hardikar, Simon Dennis, Rivaan Patil, and Kevin Shabahang**, *"Linear Attention Has Superlinear Capacity"* (`arXiv:2612.03155`) — Read in full. Capacity of a Hebbian memory that must serve every assignment of values to keys.
- **Zhecheng Hu, Yuanyi Xu, Siyu Li, Zhixu Li, and Wei Wang**, *"Why Edits Erase Untouched Facts: Capacity Separation in Delta-Rule Memory"* (`arXiv:2612.13272`) — Read in full. Fewer than 4 d_k/gamma^2 retrievable edits for coupled delta writes at raw margin gamma.
- **Şerban Sabău**, *"How Long Can a Delta-Rule Memory Keep a Changing Fact?"* (`arXiv:2612.43991`) — Read in full. Upper bound on the half-life of a stored fact.
- **Teuvo Kohonen**, *"Correlation Matrix Memories"* (`doi:10.1109/tc.1972.5008975`) — Abstract only. The correlation matrix memory.
- **Songlin Yang, Jan Kautz, and Ali Hatamizadeh**, *"Gated Delta Networks: Improving Mamba2 with Delta Rule"* (`arXiv:2412.06464`) — Read in full. The gated delta rule, which adds a decay and keeps one strength for erasing and writing.
- **Eshaan Nichani, Jason D. Lee, and Alberto Bietti**, *"Understanding Factual Recall in Transformers via Associative Memories"* (`arXiv:2412.06538`) — Read in full. Theorem 1 gives recall of N facts by a sum of outer products of spherical embeddings when d^2 is at least N times a power of log N. There different inputs have different outputs, keys and values have the same dimension, and the rivals are all outputs, stored or not. small_load_uniform takes only the stored values as rivals. For these it changes the result to an explicit load and allows unequal dimensions: for fixed ε in (0,1), d tending to infinity and d^ε ≤ r ≤ d^(1/ε), the infimum of the recall probabilities with unit writes and zero erasure over integer loads from two through rd/(10 log(rd)) tends to one. The Lean proof is its own, with an exponential moment bound for each ordered pair where the paper uses a variance bound and hypercontractivity.
- **Kunal Tyagi**, *"Capacity of a Hebbian linear-attention memory: identification against reconstruction"* (`https://hexagonmath.org/abs/2612.07274`) — Abstract only. Capacity of a Hebbian memory over all bindings of fixed keys and values.
- **Ivan Reznikov**, *"Capacity of Linear-Attention Memory (Hebbian, GLA, and DeltaNet)"* (`https://doi.org/10.5281/zenodo.25687334`) — Read in full. Worst-case capacities over all bindings of plain, decayed and fixed-step delta-rule memories.

## Disclosure

AI systems developed the mathematical proof, the Lean 4 formalization and the
texts of this package. The Lean 4 kernel checks the formal proofs. An AI
system compared the formal statements with the mathematical ones.
No human mathematician has yet refereed the proof.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
