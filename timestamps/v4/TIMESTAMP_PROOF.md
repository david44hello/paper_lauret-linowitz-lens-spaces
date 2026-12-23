# Cryptographic Timestamp Proof — paper_lauret-linowitz-lens-spaces (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_lauret-linowitz-lens-spaces (v4)`
- **Proof Package Generated:** `2026-12-23 03:39:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `df667b15653bdd6926cd6bfb5cfae17b5450e3d355a6c8b5c7b83ef92ff73f83`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:39:50 UTC** (signed by DigiCert, serial `0x64236B870A9795A125B7169CD9CCFC75`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_frozen.pdf` | 773,648 | `a25737b91e33db403ad83d95f407f4d1321f09f6d50d968430b7f8863027740a` |
| `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4.tex` | 7,414 | `3e04169cf7c288cd5689accdf6f1b98931c4a56cc3f113f9fc1c21c3af7d5603` |
| `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_source.zip` | 46,582 | `68af0dfb239f60dea881619a8a4a17baf190dc93862d620ca5844ae28ef1ce2f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `df667b15653bdd6926cd6bfb5cfae17b5450e3d355a6c8b5c7b83ef92ff73f83`) at **`2026-12-23 03:39:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_frozen.pdf.tsr` certifies `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_frozen.pdf` (SHA-256 `a25737b91e33db403ad83d95f407f4d1321f09f6d50d968430b7f8863027740a`) at **`2026-12-23 03:39:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `df667b15653bdd6926cd6bfb5cfae17b5450e3d355a6c8b5c7b83ef92ff73f83`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_frozen.pdf.ots` certifies `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_frozen.pdf` (SHA-256 `a25737b91e33db403ad83d95f407f4d1321f09f6d50d968430b7f8863027740a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550739
- **GitHub:** https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550739`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_lauret-linowitz-lens-spaces`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_frozen.pdf` and `Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
