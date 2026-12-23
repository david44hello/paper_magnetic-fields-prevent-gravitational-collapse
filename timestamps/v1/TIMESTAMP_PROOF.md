# Cryptographic Timestamp Proof — paper_magnetic-fields-prevent-gravitational-collapse (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_magnetic-fields-prevent-gravitational-collapse (v1)`
- **Proof Package Generated:** `2026-12-23 18:05:44 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5fcccb821a8e6e1962b13a59ff356e6b74c4a6b79c6e5c5161c510999f30f7f8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 18:05:43 UTC** (signed by DigiCert, serial `0x06F3630CF1ECC6A939B758F4215B4B2E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 18:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `magnetic_fields_prevent_gravitational_collapse_v1.pdf` | 879,141 | `7acff52426193dcb49bffa1d366a4648d52cb95c506c3b91c6f285d913693cd1` |
| `magnetic_fields_prevent_gravitational_collapse_v1.tex` | 121,003 | `0a64731ba9a0bc685f55d5d64f0f1ad3f77524a37bbb6e911402b0ca007e245c` |
| `magnetic_fields_prevent_gravitational_collapse_v1_source.zip` | 410,242 | `351dbd7151795b4055775026fbff607e1e6e48b5fd138619b4b123ab91f10392` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5fcccb821a8e6e1962b13a59ff356e6b74c4a6b79c6e5c5161c510999f30f7f8`) at **`2026-12-23 18:05:43 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `magnetic_fields_prevent_gravitational_collapse_v1.pdf.tsr` certifies `magnetic_fields_prevent_gravitational_collapse_v1.pdf` (SHA-256 `7acff52426193dcb49bffa1d366a4648d52cb95c506c3b91c6f285d913693cd1`) at **`2026-12-23 18:05:43 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5fcccb821a8e6e1962b13a59ff356e6b74c4a6b79c6e5c5161c510999f30f7f8`) — **Pending Bitcoin confirmation — submitted 2026-12-23 18:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `magnetic_fields_prevent_gravitational_collapse_v1.pdf.ots` certifies `magnetic_fields_prevent_gravitational_collapse_v1.pdf` (SHA-256 `7acff52426193dcb49bffa1d366a4648d52cb95c506c3b91c6f285d913693cd1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 18:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25576642
- **GitHub:** https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/tree/v1
- **Wayback Machine** (`https://zenodo.org/records/25576642`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_magnetic-fields-prevent-gravitational-collapse (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `magnetic_fields_prevent_gravitational_collapse_v1.pdf` and `magnetic_fields_prevent_gravitational_collapse_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
