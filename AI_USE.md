# Contributions and use of AI

**Exact tensor ranks for polynomial multiplication over finite fields**

Research preprint by Joshua Nunley, version 0.2.0

Joshua Nunley directed the research program, selected priorities, requested formal verification and authorized release under his name. The mathematical and editorial work involved extensive use of OpenAI Codex. The AI contribution extended to the substance of the research.

## Work performed with AI

AI work included searching for bilinear formulas, deriving the lower bounds and coverage arguments, writing the direct and hyperplane search implementations, running the computations, developing the Lean proofs and identifying the two remaining computational dependencies. Different programs here share a development history. Agreement does not exclude common errors.

Codex also prepared the manuscript, checked references, selected proof files and prepared the scripts, metadata and repository. The release workflow used fresh-context Codex reviewers to read the package apart from its development conversation. These checks may share errors with the original model. They do not constitute independent peer review.

The release preparation used GPT-6 through OpenAI Codex. The complete model and version history of earlier sessions is unavailable. No claim is made that the named author has independently verified every argument, line of code or attribution.

## What to verify

Lean proves both parts of the shift theorem over arbitrary finite fields, all twelve upper bounds and ten exact minima in the eleven-output table. The two binary lower bounds at lengths 5 by 7 and 6 by 6 rely on the mathematical coverage arguments in Sections 6 and 7 and executable searches. The Lean equivalence in Table.lean isolates both remaining exclusions.

Lean checks formal statements relative to definitions and dependencies. Readers should compare those definitions with the intended mathematical question. Automation cannot certify novelty, bibliographic completeness or the absence of modeling mistakes. Please report corrections against a specific version and identify the relevant theorem or passage.

## Changes and review for v0.2.0

OpenAI Codex derived the shift bound and matching interpolation ranges, developed the boundary case for input length equal to the field order, constructed and checked the Lean proofs, simplified the binary four-by-eight argument and consolidated the native search. It rewrote the exposition, created examples and reran the checks.

A fresh-context Codex reviewer examined the shift theorem and its Lean statements, the small cases and the finite coverage proof. This prompted an explicit upper limit on the number of independent atoms, a clarification of activity and a correction of the elimination order. The reviewer ran the short checks and independently tested the supplied 7,007 projected spaces, counting 1,206,541 bases and excluding lifts by constraints from output functionals. This used the supplied catalogue. It did not independently establish catalogue completeness, rerun the direct searches, compile Lean or check external references.

The [verification notes](VERIFY.md) and [clean Lean replay](evidence/lean.log) document testing separately. The AI review did not establish priority or replace independent human review.

## Review record for v0.1.0

A fresh-context Codex reviewer compared the bilinear model, proof statements, upper identities, catalogue and coverage arguments for the programs. The review caught a typesetting error in Section 3 where two coefficient extractions had lost their arguments. It also prompted clarification of the square intervals and the allowed range in the completion argument. The native exclusions remain outside the Lean kernel. The reviewer did not independently rerun the full searches or establish priority.

The release preparation included a clean compilation of 105 local Lean modules, with 254 printed axiom reports. See [the replay log](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/blob/v0.1.0/evidence/lean.log). This compilation was a separate step from the AI review.
