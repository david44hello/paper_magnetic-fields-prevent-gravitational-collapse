# Cryptographic Timestamp Proof — paper_magnetic-fields-prevent-gravitational-collapse (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_magnetic-fields-prevent-gravitational-collapse (v2)`
- **Proof Package Generated:** `2026-12-24 05:42:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b580d0abcc11a2b6fa740af2cba7f6909a81d9a03ab96726c6faef10173c5af3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:42:11 UTC** (signed by DigiCert, serial `0xF964CA94BF74431B635417280D6B3F80`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `magnetic_fields_prevent_gravitational_collapse_v2.pdf` | 886,449 | `dc6785d0e125ba5bcda91c3df58844a1bf70f831974e9c18e0b72205a0c25a52` |
| `magnetic_fields_prevent_gravitational_collapse_v2.tex` | 121,494 | `52e681f7cc3bbe37b71a2f9a16f1dd6e6ed67c19319ccb7e7e402b49ecaeac58` |
| `magnetic_fields_prevent_gravitational_collapse_v2_source.zip` | 410,364 | `1cd2fed1f89453a3f42048a4894eb18e847d2a0ece5e008676ee9d83ee3619ca` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b580d0abcc11a2b6fa740af2cba7f6909a81d9a03ab96726c6faef10173c5af3`) at **`2026-12-24 05:42:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `magnetic_fields_prevent_gravitational_collapse_v2.pdf.tsr` certifies `magnetic_fields_prevent_gravitational_collapse_v2.pdf` (SHA-256 `dc6785d0e125ba5bcda91c3df58844a1bf70f831974e9c18e0b72205a0c25a52`) at **`2026-12-24 05:42:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b580d0abcc11a2b6fa740af2cba7f6909a81d9a03ab96726c6faef10173c5af3`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `magnetic_fields_prevent_gravitational_collapse_v2.pdf.ots` certifies `magnetic_fields_prevent_gravitational_collapse_v2.pdf` (SHA-256 `dc6785d0e125ba5bcda91c3df58844a1bf70f831974e9c18e0b72205a0c25a52`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25587373
- **GitHub:** https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25587373`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_magnetic-fields-prevent-gravitational-collapse (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `magnetic_fields_prevent_gravitational_collapse_v2.pdf` and `magnetic_fields_prevent_gravitational_collapse_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
