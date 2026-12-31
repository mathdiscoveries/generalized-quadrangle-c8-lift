# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for generalized-quadrangle-c8-lift. | Sections 5, 8 | 3 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v9 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v11 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `9f00631809a2a5d84d06d4de211e7fa33ccf0d2ce96b1f4de2256967ffd7c786`; of this copy: `bf5b006e3285ac51b038a6b359d73d0e749f8a4e58eb1daf0891b253fe2f33a6`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c1c9841e9d0e7f0b57f53974d33117bc3fbed760689eb28ac9a887a0be64c203`; of this copy: `4a95323f37c98ed5c1f40a98a06fcb8fb9b592c9d797f9cd65ac85b753a1c70a`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `0a6bdb90688b699d490d5f2a10835ce18fa98274289e495bc4938b381becb696`; of this copy: `bf5b006e3285ac51b038a6b359d73d0e749f8a4e58eb1daf0891b253fe2f33a6`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals; a witness that the Lean receipt of this package lists as checked is marked `verified`; the original has `pending_replay` there. SHA-256 of the original: `9fb04670c610184d2500d6ff04f441017127b616a7e82a81461375a29fb1e2eb`; of this copy: `18172b1ca81a43748fe33d1feaf299a2a0d6a2402d1d702eb70a8e1b72612a79`.
