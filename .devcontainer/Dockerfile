FROM mcr.microsoft.com/devcontainers/base:ubuntu-24.04

RUN apt-get update \
    && apt-get install --no-install-recommends --yes \
        build-essential \
        ca-certificates \
        curl \
        openjdk-11-jdk \
        unzip \
        xz-utils \
    && rm -rf /var/lib/apt/lists/*

ARG SERVED_VERSION=0.9.1

RUN if [ "$(dpkg --print-architecture)" = amd64 ]; then \
        curl --fail --location --silent --show-error \
            "https://github.com/Pure-D/serve-d/releases/download/v${SERVED_VERSION}/serve-d_${SERVED_VERSION}-linux-x86_64.tar.xz" \
            --output /tmp/serve-d.tar.xz \
        && tar -xJf /tmp/serve-d.tar.xz -C /usr/local/bin serve-d \
        && rm /tmp/serve-d.tar.xz \
        && serve-d --version; \
    fi

USER vscode

RUN curl --fail --location --silent --show-error https://dlang.org/install.sh | bash -s ldc-1.41.0

ENV DLANG_HOME=/home/vscode/dlang
ENV PATH=${DLANG_HOME}/ldc-1.41.0/bin:${PATH}
ENV LIBRARY_PATH=${DLANG_HOME}/ldc-1.41.0/lib
ENV LD_LIBRARY_PATH=${DLANG_HOME}/ldc-1.41.0/lib
ENV DC=ldc2
